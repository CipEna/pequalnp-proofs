import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRup00

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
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
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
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
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b105 : ¬ v 105 := u3x1 h.g10.c1355 (neg2 b204) b1
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b57 : ¬ v 57 := u6x0 (d2570 v h) b178 (neg2 b130) b143 (neg2 b52) (neg2 b73)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b212 : ¬ v 212 := u6x0 (d2581 v h) (neg2 b204) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b135 : ¬ v 135 := u5x0 (d2582 v h) (neg2 b208) (neg2 b204) (neg2 b95) b60
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b29 : ¬ v 29 := u4x2 h.g2.c258 (neg2 b15) (neg2 b21) (neg2 b35)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b247 : ¬ v 247 := u3x0 h.g12.c1765 (neg2 b52) b29
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 244 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b204 : ¬ v 204 := u5x0 (d2583 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b9 : v 9 := u3x2 h.g10.c1366 (neg2 b205) (neg2 b160)
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16)
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b23 : ¬ v 23 := u5x0 (d2569 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b110 : ¬ v 110 := u3x1 h.g10.c1393 (neg2 b208) b4
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b195 : ¬ v 195 := u6x0 (d2575 v h) b188 b23 (neg2 b160) (neg2 b52) b186
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b197 : ¬ v 197 := u6x0 (d2576 v h) b188 b244 b23 (neg2 b52) (neg2 b73)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b57 : ¬ v 57 := u6x0 (d2570 v h) b178 (neg2 b130) b143 (neg2 b52) (neg2 b73)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b212 : ¬ v 212 := u5x2 (d2574 v h) (neg2 b120) (neg2 b208) (neg2 b15) (neg2 b3)
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d2585 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b204 : ¬ v 204 := u5x0 (d2583 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b9 : v 9 := u3x2 h.g10.c1366 (neg2 b205) (neg2 b160)
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b208 : ¬ v 208 := u6x0 (d2584 v h) b244 (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b47)
  exact u3x3 h.g13.c1845 (neg2 b255) (neg2 b57) b48

theorem d2586 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : v 135 := u5x0 (d2585 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b204 : ¬ v 204 := u5x0 (d2583 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b9 : v 9 := u3x2 h.g10.c1366 (neg2 b205) (neg2 b160)
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b208 : ¬ v 208 := u6x0 (d2584 v h) b244 (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  have b13 : v 13 := u3x2 h.g10.c1367 (neg2 b205) (neg2 b170)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b14 : ¬ v 14 := u5x3 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b76)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  exact u3x3 h.g8.c1180 (neg2 b188) (neg2 b135) b14

theorem d2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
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
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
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
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b23 : ¬ v 23 := u5x0 (d2569 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b204 : ¬ v 204 := u5x0 (d2583 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b9 : v 9 := u3x2 h.g10.c1366 (neg2 b205) (neg2 b160)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16)
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b135 : v 135 := u5x0 (d2585 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b244 : v 244 := u5x0 (d2586 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b110 : ¬ v 110 := u3x1 h.g12.c1736 (neg2 b244) b23
  have b115 : ¬ v 115 := u3x1 h.g12.c1737 (neg2 b244) b24
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b14 : v 14 := u3x2 h.g10.c1397 (neg2 b208) (neg2 b135)
  have b21 : v 21 := u3x2 h.g10.c1434 (neg2 b212) (neg2 b135)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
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
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b95 : ¬ v 95 := u4x0 (d2587 v h) (neg2 b77) (neg2 b52) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b205 : ¬ v 205 := u3x0 h.g10.c1366 (neg2 b160) b9
  have b247 : ¬ v 247 := u3x0 h.g12.c1765 (neg2 b52) b29
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b57 : ¬ v 57 := u6x0 (d2525 v h) b203 b134 b169 b202 (neg2 b75)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b120 : ¬ v 120 := u3x1 h.g10.c1358 (neg2 b204) b7
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b212 : ¬ v 212 := u5x1 (d2567 v h) (neg2 b135) (neg2 b204) (neg2 b16) (neg2 b2)
  have b34 : v 34 := u3x2 h.g12.c1777 (neg2 b248) (neg2 b130)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  exact u3x3 h.g9.c1276 (neg2 b197) (neg2 b165) b27

theorem d2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 135 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b40 : v 40 := u3x2 h.g7.c1019 (neg2 b162) (neg2 b73)
  have b39 : ¬ v 39 := u4x2 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b40)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  have b244 : ¬ v 244 := u3x0 h.g12.c1738 (neg2 b120) b25
  have b35 : ¬ v 35 := u4x3 h.g3.c330 (neg2 b24) (neg2 b28) (neg2 b31)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : ¬ v 170 := u3x1 h.g9.c1322 (neg2 b201) b35
  exact u2x2 h.g12.c1741 (neg2 b245) b170

theorem d2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 191 ∨ ¬ v 135 ∨ ¬ v 19 ∨ ¬ v 96 ∨ ¬ v 26 ∨ ¬ v 100 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  have b193 : ¬ v 193 := u4x2 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b196)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u3x3 h.g8.c1225 (neg2 b192) (neg2 b135) b21

theorem d2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 155 ∨ ¬ v 150 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b39 : ¬ v 39 := u4x2 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b40)
  have b38 : ¬ v 38 := u4x2 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b40)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b7 : v 7 := u3x2 h.g7.c990 (neg2 b158) (neg2 b75)
  have b8 : v 8 := u3x2 h.g7.c991 (neg2 b158) (neg2 b76)
  have b6 : v 6 := u3x2 h.g6.c960 (neg2 b153) (neg2 b76)
  have b5 : v 5 := u3x2 h.g6.c959 (neg2 b153) (neg2 b75)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 205 ∨ ¬ v 135 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b15 : ¬ v 15 := u4x0 (d2589 v h) (neg2 b135) (neg2 b52) (neg2 b73)
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b196 : ¬ v 196 := u8x0 (d2590 v h) b191 (neg2 b135) (neg2 b19) (neg2 b96) (neg2 b26) (neg2 b100) b190
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b192 : ¬ v 192 := u3x0 h.g8.c1225 (neg2 b135) b21
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b40 : ¬ v 40 := u5x0 (d2593 v h) (neg2 b155) (neg2 b150) (neg2 b52) (neg2 b73)
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b163 : v 163 := u8x2 (d2379 v h) (neg2 b96) (neg2 b85) b162 (neg2 b26) (neg2 b193) b198 (neg2 b104)
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b9 : v 9 := u3x2 h.g7.c1021 (neg2 b163) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b9) (neg2 b26) (neg2 b28)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b204 : ¬ v 204 := u3x0 h.g10.c1360 (neg2 b135) b13
  exact u5x5 h.g9.c1331 (neg2 b75) b202 b203 b204 b205

theorem d2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 205 ∨ ¬ v 135 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b15 : ¬ v 15 := u4x0 (d2589 v h) (neg2 b135) (neg2 b52) (neg2 b73)
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b196 : ¬ v 196 := u8x0 (d2590 v h) b191 (neg2 b135) (neg2 b19) (neg2 b96) (neg2 b26) (neg2 b100) b190
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b74 : v 74 := u9x8 (d2181 v h) (neg2 b193) b164 (neg2 b24) (neg2 b26) (neg2 b104) (neg2 b96) b198 (neg2 b76)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b40 : ¬ v 40 := u5x0 (d2593 v h) (neg2 b155) (neg2 b150) (neg2 b52) (neg2 b73)
  have b225 : ¬ v 225 := u3x0 h.g11.c1552 (neg2 b160) b40
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b163 : v 163 := u8x2 (d2379 v h) (neg2 b96) (neg2 b85) b162 (neg2 b26) (neg2 b193) b198 (neg2 b104)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b9 : v 9 := u3x2 h.g7.c1021 (neg2 b163) (neg2 b75)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b13 : ¬ v 13 := u4x1 h.g1.c116 (neg2 b2) (neg2 b44) (neg2 b49)
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  exact u3x3 h.g10.c1360 (neg2 b204) (neg2 b135) b13

theorem d2596 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 135 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : ¬ v 205 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b15 : ¬ v 15 := u4x0 (d2589 v h) (neg2 b135) (neg2 b52) (neg2 b73)
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b196 : ¬ v 196 := u8x0 (d2590 v h) b191 (neg2 b135) (neg2 b19) (neg2 b96) (neg2 b26) (neg2 b100) b190
  have b239 : ¬ v 239 := u3x0 h.g11.c1691 (neg2 b52) b15
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b28 : ¬ v 28 := u5x0 (d2594 v h) b205 (neg2 b135) (neg2 b52) (neg2 b73)
  have b193 : ¬ v 193 := u5x0 (d2595 v h) b205 (neg2 b135) (neg2 b52) (neg2 b73)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b240 : ¬ v 240 := u3x0 h.g11.c1700 (neg2 b115) b17
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b170 : ¬ v 170 := u3x1 h.g9.c1277 (neg2 b197) b28
  exact u2x2 h.g11.c1704 (neg2 b241) b170

theorem d2597 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b15 : ¬ v 15 := u4x0 (d2589 v h) (neg2 b135) (neg2 b52) (neg2 b73)
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b196 : ¬ v 196 := u8x0 (d2590 v h) b191 (neg2 b135) (neg2 b19) (neg2 b96) (neg2 b26) (neg2 b100) b190
  have b205 : v 205 := u4x0 (d2596 v h) (neg2 b135) (neg2 b52) (neg2 b73)
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  have b20 : ¬ v 20 := u4x1 h.g2.c269 (neg2 b18) (neg2 b32) (neg2 b34)
  have b197 : ¬ v 197 := u3x0 h.g9.c1276 (neg2 b165) b27
  have b193 : ¬ v 193 := u3x0 h.g9.c1231 (neg2 b165) b20
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u4x4 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192) (neg2 b195)

theorem d2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b77 : ¬ v 77 := u3x0 (d2588 v h) (neg2 b52) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b135 : ¬ v 135 := u3x0 (d2597 v h) (neg2 b52) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b29 : v 29 := u3x2 h.g12.c1765 (neg2 b247) (neg2 b52)
  have b197 : v 197 := u7x1 (d2537 v h) (neg2 b247) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b245 : ¬ v 245 := u3x0 h.g12.c1745 (neg2 b155) b25
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d2601 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 58 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 201 ∨ ¬ v 32 ∨ v 240 ∨ v 238 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b35 : ¬ v 35 := u4x3 h.g2.c270 (neg2 b18) (neg2 b21) (neg2 b32)
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b170 : ¬ v 170 := u3x1 h.g9.c1322 (neg2 b201) b35
  exact u2x2 h.g11.c1704 (neg2 b241) b170

theorem d2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 76 ∨ v 164 ∨ v 159 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 160 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g2.c276 (neg2 b15) (neg2 b18) (neg2 b36)
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b8 : v 8 := u3x2 h.g7.c991 (neg2 b158) (neg2 b76)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2603 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 105 ∨ ¬ v 76 ∨ v 191 ∨ v 109 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ v 154 ∨ ¬ v 100 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b15 : ¬ v 15 := u10x0 (d2602 v h) (neg2 b36) (neg2 b76) b164 b159 (neg2 b18) (neg2 b19) (neg2 b160) (neg2 b155) (neg2 b73)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b6 : ¬ v 6 := u8x6 (d2373 v h) (neg2 b197) b159 (neg2 b104) (neg2 b100) (neg2 b193) (neg2 b51) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b80 : ¬ v 80 := u12x5 (d2341 v h) (neg2 b38) (neg2 b155) (neg2 b26) (neg2 b160) (neg2 b18) (neg2 b24) (neg2 b19) (neg2 b31) (neg2 b32) b88 (neg2 b51)
  have b1 : ¬ v 1 := u4x0 h.g0.c86 (neg2 b5) (neg2 b36) (neg2 b38)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  exact u4x4 (d2458 v h) b109 b108 (neg2 b105) b107

theorem d2604 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 76 ∨ v 164 ∨ v 159 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 160 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b8 : v 8 := u3x2 h.g7.c991 (neg2 b158) (neg2 b76)
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2605 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 2 ∨ ¬ v 178 ∨ v 152 ∨ ¬ v 91 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b74 : v 74 := u9x8 (d2181 v h) (neg2 b193) b164 (neg2 b24) (neg2 b26) (neg2 b104) (neg2 b96) b198 (neg2 b76)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b48 : ¬ v 48 := u4x3 h.g1.c115 (neg2 b2) (neg2 b11) (neg2 b44)
  exact u3x3 h.g6.c822 (neg2 b132) (neg2 b74) b48

theorem d2606 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 91 ∨ v 191 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b38 : ¬ v 38 := u13x0 (d2604 v h) (neg2 b76) b164 b159 (neg2 b18) (neg2 b19) (neg2 b24) (neg2 b31) (neg2 b160) (neg2 b32) (neg2 b26) (neg2 b155) (neg2 b73)
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b60 : ¬ v 60 := u13x0 (d2603 v h) (neg2 b105) (neg2 b76) b191 b109 (neg2 b18) (neg2 b19) (neg2 b24) (neg2 b31) b154 (neg2 b100) (neg2 b197) (neg2 b73)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b193 : ¬ v 193 := u8x0 (d2605 v h) (neg2 b2) (neg2 b178) b152 (neg2 b91) (neg2 b96) (neg2 b100) (neg2 b73)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b40 : v 40 := u3x2 h.g7.c1019 (neg2 b162) (neg2 b73)
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2607 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 160 ∨ ¬ v 155 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  exact u4x4 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b18) (neg2 b19)

theorem d2608 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 100 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b245 : ¬ v 245 := u3x0 h.g12.c1745 (neg2 b155) b25
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b191 : ¬ v 191 := u9x0 (d2601 v h) (neg2 b58) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b240 b238
  have b179 : ¬ v 179 := u5x0 (d2607 v h) (neg2 b18) (neg2 b19) (neg2 b160) (neg2 b155)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b91 : ¬ v 91 := u7x1 (d2606 v h) (neg2 b178) b191 (neg2 b96) (neg2 b100) (neg2 b197) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b40 : v 40 := u12x0 (d2343 v h) (neg2 b26) (neg2 b85) (neg2 b247) (neg2 b160) (neg2 b80) b109 b25 (neg2 b24) (neg2 b31) b88 (neg2 b90)
  have b39 : v 39 := u3x2 h.g11.c1551 (neg2 b225) (neg2 b155)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 160 ∨ ¬ v 155 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g11.c1551 (neg2 b225) (neg2 b155)
  have b40 : v 40 := u3x2 h.g11.c1552 (neg2 b225) (neg2 b160)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d2610 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 3 ∨ v 191 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 105 ∨ ¬ v 26 ∨ ¬ v 197 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x2 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b19)
  have b24 : ¬ v 24 := u4x2 h.g1.c160 (neg2 b6) (neg2 b10) (neg2 b26)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b150 : ¬ v 150 := u3x1 h.g9.c1274 (neg2 b197) b24
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u2x2 h.g8.c1226 (neg2 b193) b150

theorem d2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 113 ∨ ¬ v 243 ∨ v 164 ∨ ¬ v 19 ∨ ¬ v 178 ∨ v 96 ∨ ¬ v 160 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b145 : ¬ v 145 := u3x1 h.g9.c1273 (neg2 b197) b23
  have b53 : ¬ v 53 := u3x1 h.g12.c1729 (neg2 b243) b23
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b10 : ¬ v 10 := u9x0 (d2610 v h) (neg2 b3) b191 (neg2 b6) (neg2 b19) (neg2 b105) (neg2 b26) (neg2 b197) b190
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b51 : ¬ v 51 := u3x1 h.g7.c1014 (neg2 b162) b9
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b44 : v 44 := u3x2 h.g5.c698 (neg2 b112) (neg2 b74)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b15 : ¬ v 15 := u4x0 h.g2.c295 (neg2 b16) (neg2 b43) (neg2 b44)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  exact u3x3 h.g4.c470 (neg2 b61) (neg2 b77) b15

theorem d2613 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 100 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b28) (neg2 b29) (neg2 b35)

theorem d2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b164 : v 164 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b47 : ¬ v 47 := u4x2 (d2380 v h) (neg2 b164) (neg2 b100) (neg2 b86)
  exact u3x3 h.g4.c641 (neg2 b104) (neg2 b88) b47

theorem d2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 95 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b4 : v 4 := u3x2 h.g5.c701 (neg2 b113) (neg2 b76)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g1.c196 (neg2 b4) (neg2 b6) (neg2 b37) (neg2 b38)

theorem d2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 201 ∨ ¬ v 32 ∨ ¬ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b25 : v 25 := u3x2 h.g12.c1745 (neg2 b245) (neg2 b155)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  exact u4x4 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32) (neg2 b35)

theorem d2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 178 ∨ ¬ v 243 ∨ v 164 ∨ v 96 ∨ ¬ v 160 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b113 : v 113 := u12x1 (d2611 v h) (neg2 b107) (neg2 b243) b164 (neg2 b19) (neg2 b178) b96 (neg2 b160) (neg2 b26) (neg2 b85) (neg2 b197) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b95 : ¬ v 95 := u3x1 (d2616 v h) (neg2 b113) (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  exact u3x3 (d2455 v h) b95 b96 b94

theorem d2620 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 201 ∨ ¬ v 100 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b39 : v 39 := u3x2 h.g11.c1551 (neg2 b225) (neg2 b155)
  have b40 : v 40 := u3x2 h.g11.c1552 (neg2 b225) (neg2 b160)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b39)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : ¬ v 167 := u3x0 h.g7.c1050 (neg2 b73) b41
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d2624 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 162 ∨ ¬ v 107 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u3x2 h.g7.c1019 (neg2 b162) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  exact u4x4 h.g0.c88 (neg2 b1) (neg2 b9) (neg2 b36) (neg2 b40)

theorem d2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 118 ∨ v 108 ∨ ¬ v 243 ∨ v 164 ∨ v 109 ∨ v 96 ∨ ¬ v 160 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b19 : ¬ v 19 := u11x1 (d2619 v h) (neg2 b107) (neg2 b178) (neg2 b243) b164 b96 (neg2 b160) (neg2 b26) (neg2 b85) (neg2 b197) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b60 : ¬ v 60 := u4x0 (d2624 v h) (neg2 b162) (neg2 b107) (neg2 b73)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b191 : ¬ v 191 := u4x3 h.g13.c1909 (neg2 b61) (neg2 b95) (neg2 b178)
  have b117 : ¬ v 117 := u3x0 h.g5.c729 (neg2 b74) b45
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b119 : v 119 := u4x0 (d2460 v h) b118 b117 (neg2 b115)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : v 87 := u2x1 h.g5.c737 (neg2 b119)
  exact u4x4 (d2474 v h) b251 (neg2 b87) b250 b253

theorem d2627 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 29 ∨ ¬ v 179 ∨ ¬ v 32 ∨ ¬ v 155 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b187 : ¬ v 187 := u4x3 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2629 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 158 ∨ ¬ v 60 ∨ ¬ v 179 ∨ ¬ v 155 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u3x1 h.g7.c991 (neg2 b158) b8
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2630 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b96 : ¬ v 96 := u5x0 (d2608 v h) (neg2 b100) b135 (neg2 b197) (neg2 b73)
  have b109 : ¬ v 109 := u4x0 (d2613 v h) (neg2 b100) (neg2 b197) (neg2 b73)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b245 : ¬ v 245 := u4x0 (d2617 v h) (neg2 b201) (neg2 b32) (neg2 b197)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b225 : ¬ v 225 := u5x0 (d2620 v h) (neg2 b201) (neg2 b100) (neg2 b155) (neg2 b73)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b178 : ¬ v 178 := u12x0 (d2625 v h) b118 b108 (neg2 b243) b164 b109 b96 (neg2 b160) (neg2 b26) (neg2 b85) (neg2 b197) (neg2 b73)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b26)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b60 : v 60 := u6x0 (d2627 v h) (neg2 b29) (neg2 b179) (neg2 b32) (neg2 b155) b186
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b8 : v 8 := u6x0 (d2629 v h) (neg2 b158) (neg2 b60) (neg2 b179) (neg2 b155) b186
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b10 : ¬ v 10 := u4x3 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : ¬ v 76 := u3x1 h.g7.c1022 (neg2 b163) b10
  exact u2x2 h.g4.c508 (neg2 b91) b76

theorem d2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 152 ∨ ¬ v 58 ∨ v 119 ∨ ¬ v 99 ∨ v 102 ∨ ¬ v 51 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 29 ∨ ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b60 : v 60 := u6x0 (d2627 v h) (neg2 b29) (neg2 b179) (neg2 b32) (neg2 b155) b186
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b98 : ¬ v 98 := u3x0 h.g4.c586 (neg2 b73) b39
  have b253 : ¬ v 253 := u3x0 h.g12.c1820 (neg2 b155) b39
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b91 : ¬ v 91 := u10x0 (d2631 v h) b152 (neg2 b58) b119 (neg2 b99) b102 (neg2 b51) (neg2 b7) (neg2 b32) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : ¬ v 145 := u3x1 h.g9.c1273 (neg2 b197) b23
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d2633 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 105 ∨ ¬ v 29 ∨ ¬ v 32 ∨ v 100 ∨ v 256 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  have b98 : ¬ v 98 := u3x0 h.g4.c586 (neg2 b73) b39
  have b225 : ¬ v 225 := u3x0 h.g11.c1551 (neg2 b155) b39
  have b253 : ¬ v 253 := u3x0 h.g12.c1820 (neg2 b155) b39
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d2634 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b100 : ¬ v 100 := fun z => rejected (Or.inr z)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : v 98 := u3x2 (d2456 v h) b100 b99
  exact u2x2 h.g13.c2025 (neg2 b91) (neg2 b98)

theorem d2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 30 ∨ v 31 ∨ ¬ v 91 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  have b21 : ¬ v 21 := u4x1 h.g2.c242 (neg2 b16) (neg2 b23) (neg2 b28)
  have b14 : ¬ v 14 := u4x1 h.g1.c162 (neg2 b6) (neg2 b24) (neg2 b28)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b58 : ¬ v 58 := u3x1 h.g8.c1173 (neg2 b187) b14
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b28) (neg2 b36) (neg2 b42)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b140 : ¬ v 140 := u3x1 h.g9.c1272 (neg2 b197) b22
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : ¬ v 178 := u8x6 (d2420 v h) (neg2 b99) b31 (neg2 b95) (neg2 b91) (neg2 b197) (neg2 b157) (neg2 b51)
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d2636 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 91 ∨ ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  have b178 : ¬ v 178 := u8x6 (d2420 v h) (neg2 b99) b31 (neg2 b95) (neg2 b91) (neg2 b197) (neg2 b157) (neg2 b51)
  have b29 : ¬ v 29 := u4x0 h.g3.c381 (neg2 b32) (neg2 b36) (neg2 b39)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2637 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 58 ∨ ¬ v 99 ∨ ¬ v 91 ∨ ¬ v 32 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b38 : ¬ v 38 := u4x2 h.g1.c201 (neg2 b6) (neg2 b8) (neg2 b39)
  have b152 : v 152 := u10x1 (d2631 v h) (neg2 b91) (neg2 b58) b119 (neg2 b99) b102 (neg2 b51) (neg2 b7) (neg2 b32) (neg2 b73)
  exact u3x3 h.g6.c957 (neg2 b152) (neg2 b73) b38

theorem d2638 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b187 : ¬ v 187 := u7x0 (d2635 v h) b30 b31 (neg2 b91) b135 (neg2 b197) (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b58 : v 58 := u6x0 (d2636 v h) (neg2 b91) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b157 : ¬ v 157 := u7x0 (d2637 v h) (neg2 b58) (neg2 b99) (neg2 b91) (neg2 b32) (neg2 b51) (neg2 b73)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b7 : ¬ v 7 := u10x7 (d2631 v h) (neg2 b91) b152 (neg2 b58) b119 (neg2 b99) b102 (neg2 b51) (neg2 b32) (neg2 b73)
  have b117 : v 117 := u8x5 (d2478 v h) b17 b191 b119 (neg2 b77) b152 b154 b190
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b179 : ¬ v 179 := u3x0 h.g8.c1139 (neg2 b155) b7
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b2 : ¬ v 2 := u4x0 h.g0.c49 (neg2 b5) (neg2 b23) (neg2 b24)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 h.g8.c1130 (neg2 b178) (neg2 b110) b2

theorem d2639 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 159 ∨ ¬ v 99 ∨ v 112 ∨ v 187 ∨ ¬ v 37 ∨ v 107 ∨ ¬ v 36 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b80 : ¬ v 80 := u3x1 h.g4.c593 (neg2 b99) b39
  have b87 : ¬ v 87 := u3x1 h.g7.c1002 (neg2 b159) b39
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b23 : v 23 := u3x2 h.g9.c1273 (neg2 b197) (neg2 b145)
  exact u4x4 h.g3.c337 (neg2 b22) (neg2 b23) (neg2 b36) (neg2 b37)

theorem d2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 39 ∨ ¬ v 88 ∨ v 172 ∨ ¬ v 99 ∨ ¬ v 36 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b46 : ¬ v 46 := u4x3 h.g3.c423 (neg2 b36) (neg2 b39) (neg2 b43)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b81 : ¬ v 81 := u3x1 h.g4.c594 (neg2 b99) b46
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  exact u2x2 h.g7.c1083 (neg2 b173) b81

theorem d2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 172 ∨ ¬ v 99 ∨ v 112 ∨ ¬ v 3 ∨ v 187 ∨ ¬ v 2 ∨ ¬ v 37 ∨ v 107 ∨ v 102 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b39 : v 39 := u10x0 (d2639 v h) (neg2 b159) (neg2 b99) b112 b187 (neg2 b37) b107 (neg2 b36) (neg2 b197) (neg2 b73)
  have b29 : ¬ v 29 := u4x0 h.g3.c381 (neg2 b32) (neg2 b36) (neg2 b39)
  have b8 : ¬ v 8 := u4x1 h.g1.c192 (neg2 b3) (neg2 b36) (neg2 b39)
  have b7 : ¬ v 7 := u4x1 h.g0.c92 (neg2 b2) (neg2 b37) (neg2 b39)
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b32) (neg2 b37) (neg2 b39)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b179 : ¬ v 179 := u3x0 h.g8.c1139 (neg2 b155) b7
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : ¬ v 109 := u7x0 (d2640 v h) (neg2 b39) (neg2 b88) b172 (neg2 b99) (neg2 b36) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b22 : v 22 := u3x2 h.g5.c672 (neg2 b108) (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g5.c673 (neg2 b108) b29
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b114 : v 114 := u4x3 (d2459 v h) b113 b112 (neg2 b110)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  exact u3x3 h.g5.c711 (neg2 b114) (neg2 b86) b30

theorem d2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 36 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  have b8 : v 8 := u3x2 h.g7.c984 (neg2 b157) (neg2 b69)
  exact u4x4 h.g1.c192 (neg2 b3) (neg2 b8) (neg2 b36) (neg2 b39)

theorem d2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 46 ∨ ¬ v 25 ∨ ¬ v 81 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b47 : v 47 := u3x2 h.g4.c634 (neg2 b103) (neg2 b81)
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b26) (neg2 b46) (neg2 b47)

theorem d2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 144 ∨ ¬ v 86 ∨ ¬ v 25 ∨ ¬ v 78 ∨ ¬ v 90 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 60 ∨ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c381 (neg2 b32) (neg2 b36) (neg2 b39)
  have b22 : ¬ v 22 := u4x0 h.g3.c339 (neg2 b25) (neg2 b36) (neg2 b39)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  exact u7x7 (d2270 v h) (neg2 b90) b143 b108 b109 b144 (neg2 b60) b176

theorem d2645 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ ¬ v 158 ∨ ¬ v 99 ∨ ¬ v 90 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : ¬ v 102 := u2x0 (d2245 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b98 : ¬ v 98 := u4x0 (d2208 v h) b96 (neg2 b51) (neg2 b69)
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b103 : ¬ v 103 := u5x0 (d2643 v h) (neg2 b46) (neg2 b25) (neg2 b81) b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b39 : ¬ v 39 := u10x0 (d2644 v h) b144 (neg2 b86) (neg2 b25) (neg2 b78) (neg2 b90) (neg2 b32) (neg2 b36) (neg2 b60) b176
  have b253 : ¬ v 253 := u3x0 h.g12.c1820 (neg2 b155) b39
  have b80 : ¬ v 80 := u3x1 h.g4.c593 (neg2 b99) b39
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b143 : v 143 := u7x1 (d2270 v h) (neg2 b90) b108 b109 b144 (neg2 b60) b176
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b22 : v 22 := u3x2 h.g6.c900 (neg2 b143) (neg2 b78)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b8 : ¬ v 8 := u4x1 h.g1.c150 (neg2 b3) (neg2 b22) (neg2 b25)
  exact u6x6 (d2629 v h) b8 (neg2 b158) (neg2 b60) (neg2 b179) (neg2 b155) b186

theorem d2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b179 : ¬ v 179 := u6x0 (d2632 v h) (neg2 b29) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b105 : ¬ v 105 := u8x1 (d2633 v h) b39 (neg2 b29) (neg2 b32) b100 b256 (neg2 b155) (neg2 b73)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 99 ∨ v 29 ∨ ¬ v 90 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b98 : ¬ v 98 := u4x0 (d2208 v h) b96 (neg2 b51) (neg2 b69)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b102 : ¬ v 102 := u2x0 (d2245 v h) (neg2 b90)
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b144 : v 144 := u8x0 (d2645 v h) (neg2 b158) (neg2 b99) (neg2 b90) (neg2 b32) (neg2 b60) (neg2 b155) (neg2 b73)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b86 : ¬ v 86 := u3x1 h.g6.c908 (neg2 b144) b29
  have b103 : ¬ v 103 := u5x0 (d2643 v h) (neg2 b46) (neg2 b25) (neg2 b81) b98
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u5x0 (d2646 v h) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b91 : ¬ v 91 := u5x0 (d2638 v h) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b157 : ¬ v 157 := u5x0 (d2642 v h) (neg2 b3) (neg2 b69) (neg2 b36) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b102 : ¬ v 102 := u2x0 (d2245 v h) (neg2 b90)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b158 : ¬ v 158 := u8x0 (d2647 v h) (neg2 b99) b29 (neg2 b90) (neg2 b32) (neg2 b60) (neg2 b155) (neg2 b73)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b172 : v 172 := u14x1 (d2641 v h) (neg2 b159) (neg2 b99) b112 (neg2 b3) b187 (neg2 b2) (neg2 b37) b107 b102 (neg2 b32) (neg2 b36) (neg2 b197) (neg2 b73)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  exact u2x2 h.g12.c1839 (neg2 b255) (neg2 b74)

theorem d2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b91 : ¬ v 91 := u5x0 (d2638 v h) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b99 : ¬ v 99 := u5x0 (d2648 v h) (neg2 b32) b135 (neg2 b197) (neg2 b73)
  have b98 : v 98 := u3x2 (d2456 v h) b100 b99
  have b96 : ¬ v 96 := u2x0 h.g13.c2093 (neg2 b98)
  exact u4x4 (d2208 v h) (neg2 b98) b96 (neg2 b51) (neg2 b69)

theorem d2650 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b91 : ¬ v 91 := u2x0 h.g13.c2025 (neg2 b98)
  have b96 : ¬ v 96 := u2x0 h.g13.c2093 (neg2 b98)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : ¬ v 69 := u4x3 (d2208 v h) (neg2 b98) b96 (neg2 b51)
  exact u2x2 h.g4.c500 (neg2 b90) b69

theorem d2651 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 29 ∨ ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  exact u5x5 (d2322 v h) b29 b108 b143 (neg2 b86) (neg2 b90)

theorem d2652 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 46 ∨ ¬ v 158 ∨ ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 78 ∨ ¬ v 60 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g1.c150 (neg2 b3) (neg2 b22) (neg2 b25)
  have b43 : ¬ v 43 := u4x2 h.g3.c360 (neg2 b22) (neg2 b25) (neg2 b46)
  have b179 : ¬ v 179 := u6x3 (d2629 v h) b8 (neg2 b158) (neg2 b60) (neg2 b155) b186
  have b108 : ¬ v 108 := u3x0 h.g5.c674 (neg2 b81) b43
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 114 ∨ ¬ v 25 ∨ v 112 ∨ ¬ v 3 ∨ v 187 ∨ ¬ v 37 ∨ ¬ v 78 ∨ ¬ v 36 ∨ ¬ v 155 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u4x1 h.g1.c150 (neg2 b3) (neg2 b22) (neg2 b25)
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2654 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 46 ∨ ¬ v 81 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 247 ∨ ¬ v 104 ∨ v 201 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 155 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b9 : ¬ v 9 := u4x1 h.g0.c93 (neg2 b2) (neg2 b37) (neg2 b40)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b39 : v 39 := u3x2 h.g12.c1820 (neg2 b253) (neg2 b155)
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b47 : ¬ v 47 := u4x3 h.g3.c436 (neg2 b39) (neg2 b40) (neg2 b46)
  have b128 : v 128 := u7x3 (d2385 v h) b33 (neg2 b247) b201 (neg2 b86) b127 b198
  exact u3x3 h.g6.c798 (neg2 b128) (neg2 b81) b47

theorem d2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b32 : ¬ v 32 := u4x0 (d2649 v h) b135 (neg2 b197) (neg2 b73)
  have b249 : ¬ v 249 := u3x0 h.g12.c1782 (neg2 b155) b32
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b201 : ¬ v 201 := u3x0 h.g9.c1320 (neg2 b155) b32
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b157 : ¬ v 157 := u5x0 (d2642 v h) (neg2 b3) (neg2 b69) (neg2 b36) (neg2 b73)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b29 : v 29 := u9x0 (d2652 v h) (neg2 b46) (neg2 b158) (neg2 b90) (neg2 b86) (neg2 b78) (neg2 b60) (neg2 b155) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b22 : ¬ v 22 := u11x0 (d2653 v h) b114 (neg2 b25) b112 (neg2 b3) b187 (neg2 b37) (neg2 b78) (neg2 b36) (neg2 b155) b186
  have b140 : ¬ v 140 := u3x1 h.g9.c1272 (neg2 b197) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b87 : ¬ v 87 := u13x0 (d2654 v h) (neg2 b29) (neg2 b46) (neg2 b81) (neg2 b2) (neg2 b37) (neg2 b247) (neg2 b104) b201 (neg2 b36) (neg2 b51) (neg2 b155) (neg2 b73)
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  exact u2x2 h.g5.c675 (neg2 b109) b87

theorem d2656 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b100 : ¬ v 100 := u4x0 (d2630 v h) b135 (neg2 b197) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b32 : ¬ v 32 := u4x0 (d2649 v h) b135 (neg2 b197) (neg2 b73)
  have b249 : ¬ v 249 := u3x0 h.g12.c1782 (neg2 b155) b32
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b90 : ¬ v 90 := u4x0 (d2655 v h) b135 (neg2 b197) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b3 : ¬ v 3 := u4x0 h.g1.c192 (neg2 b8) (neg2 b36) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g0.c87 (neg2 b7) (neg2 b36) (neg2 b39)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b46 : ¬ v 46 := u4x3 h.g3.c423 (neg2 b36) (neg2 b39) (neg2 b43)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b81 : ¬ v 81 := u3x1 h.g4.c594 (neg2 b99) b46
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  exact u2x2 h.g5.c675 (neg2 b109) b87

theorem d2657 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 173 ∨ ¬ v 24 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 60 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b14 : ¬ v 14 := u4x1 h.g1.c162 (neg2 b6) (neg2 b24) (neg2 b28)
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b49 : ¬ v 49 := u4x3 h.g3.c426 (neg2 b36) (neg2 b42) (neg2 b43)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  exact u3x3 h.g6.c854 (neg2 b137) (neg2 b74) b49

theorem d2659 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 74 ∨ ¬ v 43 ∨ v 109 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b14 : ¬ v 14 := u4x1 h.g1.c162 (neg2 b6) (neg2 b24) (neg2 b28)
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b22 : ¬ v 22 := u4x0 h.g3.c363 (neg2 b28) (neg2 b43) (neg2 b49)
  have b1 : ¬ v 1 := u4x0 h.g1.c111 (neg2 b13) (neg2 b43) (neg2 b49)
  have b140 : ¬ v 140 := u3x1 h.g9.c1272 (neg2 b197) b22
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d2660 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 188 ∨ v 208 ∨ v 4 ∨ ¬ v 24 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  exact u3x3 h.g10.c1386 (neg2 b207) (neg2 b53) b4

theorem d2661 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 76 ∨ ¬ v 36 ∨ ¬ v 99 := by
  apply Classical.byContradiction
  intro rejected
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b3 : v 3 := u3x2 h.g5.c670 (neg2 b108) (neg2 b76)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  exact u4x4 h.g1.c192 (neg2 b3) (neg2 b8) (neg2 b36) (neg2 b39)

theorem d2662 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 43 ∨ v 87 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u4x0 (d2661 v h) (neg2 b76) (neg2 b36) (neg2 b99)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b217 : ¬ v 217 := u3x0 h.g11.c1476 (neg2 b155) b25
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b28 : ¬ v 28 := u8x0 (d2659 v h) (neg2 b74) (neg2 b43) b109 (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b216 : ¬ v 216 := u3x0 h.g10.c1471 (neg2 b135) b28
  have b138 : ¬ v 138 := u3x0 h.g6.c859 (neg2 b78) b28
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b57 : v 57 := u2x1 h.g10.c1457 (neg2 b215)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b1 : ¬ v 1 := u4x0 h.g1.c111 (neg2 b13) (neg2 b43) (neg2 b49)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b188 : v 188 := u9x1 (d2660 v h) (neg2 b140) b208 b4 (neg2 b24) (neg2 b6) (neg2 b76) (neg2 b197) (neg2 b73)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  exact u3x3 h.g8.c1180 (neg2 b188) (neg2 b135) b14

theorem d2663 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 43 ∨ v 81 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : ¬ v 102 := u2x1 h.g14.c2145 (neg2 b99)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : ¬ v 170 := u8x0 (d2657 v h) b173 (neg2 b24) (neg2 b6) (neg2 b76) (neg2 b60) (neg2 b197) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b74 : ¬ v 74 := u7x0 (d2662 v h) (neg2 b43) b87 (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g7.c1001 (neg2 b159) (neg2 b86)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b58 : ¬ v 58 := u10x2 (d2631 v h) (neg2 b91) b152 b119 (neg2 b99) b102 (neg2 b51) (neg2 b7) (neg2 b32) (neg2 b73)
  have b199 : ¬ v 199 := u9x2 (d2435 v h) (neg2 b95) (neg2 b18) (neg2 b91) (neg2 b6) (neg2 b179) (neg2 b7) (neg2 b32) (neg2 b51)
  have b26 : ¬ v 26 := u4x1 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b160 : ¬ v 160 := u3x1 h.g9.c1275 (neg2 b197) b26
  have b33 : ¬ v 33 := u4x1 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 200 ∨ ¬ v 1 ∨ v 154 ∨ v 31 ∨ ¬ v 47 ∨ v 152 ∨ ¬ v 43 ∨ v 119 ∨ v 17 ∨ ¬ v 24 ∨ ¬ v 77 ∨ ¬ v 51 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b5 : ¬ v 5 := u4x1 h.g0.c44 (neg2 b1) (neg2 b22) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b160 : ¬ v 160 := u3x1 h.g9.c1275 (neg2 b197) b26
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  exact u3x3 h.g9.c1305 (neg2 b199) (neg2 b54) b31

theorem d2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 215 ∨ v 179 ∨ v 189 ∨ v 193 ∨ v 30 ∨ ¬ v 88 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b215 : v 215 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b102 : ¬ v 102 := u2x1 h.g14.c2145 (neg2 b99)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b62 : ¬ v 62 := u2x0 h.g13.c1944 (neg2 b99)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b53 : ¬ v 53 := u3x1 h.g9.c1304 (neg2 b199) b30
  have b26 : v 26 := u3x2 h.g10.c1463 (neg2 b215) (neg2 b56)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b255 : ¬ v 255 := u11x7 (d2359 v h) (neg2 b78) (neg2 b91) b193 b189 b179 b62 (neg2 b77) (neg2 b47) (neg2 b26) (neg2 b24)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 h.g13.c1848 (neg2 b256) (neg2 b110) b44

theorem d2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 81 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : ¬ v 170 := u8x0 (d2657 v h) b173 (neg2 b24) (neg2 b6) (neg2 b76) (neg2 b60) (neg2 b197) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b108 : ¬ v 108 := u4x0 (d2661 v h) (neg2 b76) (neg2 b36) (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b217 : ¬ v 217 := u3x0 h.g11.c1476 (neg2 b155) b25
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g14.c2145 (neg2 b99)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b62 : ¬ v 62 := u2x0 h.g13.c1944 (neg2 b99)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b74 : ¬ v 74 := u7x0 (d2662 v h) (neg2 b43) b87 (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b32 : v 32 := u3x2 h.g7.c1001 (neg2 b159) (neg2 b86)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b179 : ¬ v 179 := u7x0 (d2663 v h) (neg2 b43) b81 (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b9 : ¬ v 9 := u4x1 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b22 : ¬ v 22 := u15x0 (d2665 v h) b200 (neg2 b1) b154 b31 (neg2 b47) b152 (neg2 b43) b119 b17 (neg2 b24) (neg2 b77) (neg2 b51) (neg2 b197) (neg2 b73)
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b57 : v 57 := u2x1 h.g10.c1457 (neg2 b215)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b199 : ¬ v 199 := u10x0 (d2666 v h) (neg2 b215) b179 b189 b193 b30 (neg2 b88) (neg2 b91) (neg2 b99) (neg2 b73)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b26 : v 26 := u3x2 h.g9.c1275 (neg2 b197) (neg2 b160)
  have b255 : ¬ v 255 := u11x7 (d2359 v h) (neg2 b78) (neg2 b91) b193 b189 b179 b62 (neg2 b77) (neg2 b47) (neg2 b26) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b110 : ¬ v 110 := u3x1 h.g13.c1848 (neg2 b256) b44
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  exact u2x2 h.g8.c1166 (neg2 b187) b53

theorem d2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 209 ∨ ¬ v 33 ∨ v 44 ∨ v 30 ∨ ¬ v 47 ∨ ¬ v 88 ∨ v 249 ∨ v 4 ∨ ¬ v 86 ∨ ¬ v 76 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b255 : ¬ v 255 := u3x0 h.g13.c1841 (neg2 b53) b44
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b34 : v 34 := u3x2 h.g12.c1777 (neg2 b248) (neg2 b130)
  have b48 : v 48 := u3x2 h.g13.c1852 (neg2 b256) (neg2 b130)
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b47) (neg2 b48)

theorem d2669 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 189 ∨ v 193 ∨ v 30 ∨ ¬ v 47 ∨ ¬ v 88 ∨ v 162 ∨ v 142 ∨ v 249 ∨ v 163 ∨ ¬ v 86 ∨ ¬ v 24 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b26 : v 26 := u3x2 h.g9.c1275 (neg2 b197) (neg2 b160)
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b33 : v 33 := u3x2 h.g7.c1032 (neg2 b164) (neg2 b86)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b53 : ¬ v 53 := u12x0 (d2668 v h) b209 (neg2 b33) b44 b30 (neg2 b47) (neg2 b88) b249 b4 (neg2 b86) (neg2 b76) (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  exact u11x11 (d2361 v h) (neg2 b47) (neg2 b110) (neg2 b115) b142 b118 b113 (neg2 b24) (neg2 b51) (neg2 b95) (neg2 b23) (neg2 b26)

theorem d2670 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 26 ∨ v 189 ∨ v 193 ∨ ¬ v 47 ∨ v 142 ∨ ¬ v 24 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  exact u11x11 (d2361 v h) (neg2 b47) (neg2 b110) (neg2 b115) b142 b118 b113 (neg2 b24) (neg2 b51) (neg2 b95) (neg2 b23) (neg2 b26)

theorem d2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 201 ∨ v 189 ∨ v 193 ∨ v 30 ∨ ¬ v 47 ∨ ¬ v 88 ∨ v 142 ∨ v 43 ∨ v 114 ∨ ¬ v 24 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b187 : v 187 := u12x0 (d2670 v h) (neg2 b26) b189 b193 (neg2 b47) b142 (neg2 b24) (neg2 b95) (neg2 b23) (neg2 b91) (neg2 b51) (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b112 : ¬ v 112 := u2x0 h.g5.c692 (neg2 b53)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b255 : ¬ v 255 := u3x0 h.g13.c1841 (neg2 b53) b44
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b105 : ¬ v 105 := u3x1 h.g13.c1847 (neg2 b256) b43
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b140 : ¬ v 140 := u9x0 (d2660 v h) b188 b208 b4 (neg2 b24) (neg2 b6) (neg2 b76) (neg2 b197) (neg2 b73)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 128 ∨ v 201 ∨ v 30 ∨ ¬ v 32 ∨ v 129 ∨ v 249 ∨ ¬ v 86 ∨ ¬ v 8 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b127 : v 127 := u4x0 (d2462 v h) b128 (neg2 b125) b129
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b14 : ¬ v 14 := u4x1 h.g1.c186 (neg2 b8) (neg2 b32) (neg2 b35)
  have b9 : v 9 := u3x2 h.g5.c786 (neg2 b127) (neg2 b51)
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b13 : ¬ v 13 := u4x1 h.g0.c83 (neg2 b9) (neg2 b33) (neg2 b35)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  exact u3x3 h.g6.c849 (neg2 b137) (neg2 b51) b13

theorem d2673 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g14.c2145 (neg2 b99)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : ¬ v 170 := u8x0 (d2657 v h) b173 (neg2 b24) (neg2 b6) (neg2 b76) (neg2 b60) (neg2 b197) (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b43 : ¬ v 43 := u6x0 (d2667 v h) b81 (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b32 : v 32 := u3x2 h.g7.c1001 (neg2 b159) (neg2 b86)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b160 : ¬ v 160 := u18x0 (d2669 v h) b189 b193 b30 (neg2 b47) (neg2 b88) b162 b142 b249 b163 (neg2 b86) (neg2 b24) (neg2 b95) (neg2 b23) (neg2 b91) (neg2 b51) (neg2 b197) (neg2 b73)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b26 : ¬ v 26 := u17x0 (d2671 v h) b201 b189 b193 b30 (neg2 b47) (neg2 b88) b142 b43 b114 (neg2 b24) (neg2 b95) (neg2 b23) (neg2 b91) (neg2 b51) (neg2 b197) (neg2 b73)
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b53 : ¬ v 53 := u13x0 (d2672 v h) b128 b201 b30 (neg2 b32) b129 b249 (neg2 b86) (neg2 b8) (neg2 b76) (neg2 b51) (neg2 b135) (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b21 : v 21 := u3x2 h.g8.c1225 (neg2 b192) (neg2 b135)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b81 : v 81 := u5x0 (d2673 v h) (neg2 b91) (neg2 b99) (neg2 b197) (neg2 b73)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  exact u4x4 h.g2.c222 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2676 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u4x0 (d2674 v h) (neg2 b99) (neg2 b197) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b157 : ¬ v 157 := u5x0 (d2642 v h) (neg2 b3) (neg2 b69) (neg2 b36) (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b253 : ¬ v 253 := u3x0 h.g12.c1820 (neg2 b155) b39
  have b80 : ¬ v 80 := u3x1 h.g4.c593 (neg2 b99) b39
  have b159 : ¬ v 159 := u10x1 (d2639 v h) b39 (neg2 b99) b112 b187 (neg2 b37) b107 (neg2 b36) (neg2 b197) (neg2 b73)
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b22 : ¬ v 22 := u11x0 (d2653 v h) b114 (neg2 b25) b112 (neg2 b3) b187 (neg2 b37) (neg2 b78) (neg2 b36) (neg2 b155) b186
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b140 : ¬ v 140 := u3x1 h.g9.c1272 (neg2 b197) b22
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b60 : v 60 := u2x1 (d2565 v h) (neg2 b99)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b91 : ¬ v 91 := u4x0 (d2674 v h) (neg2 b99) (neg2 b197) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b39 : v 39 := u4x0 (d2676 v h) (neg2 b99) (neg2 b197) (neg2 b73)
  have b8 : ¬ v 8 := u4x1 h.g1.c192 (neg2 b3) (neg2 b36) (neg2 b39)
  have b7 : ¬ v 7 := u4x1 h.g0.c92 (neg2 b2) (neg2 b37) (neg2 b39)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b179 : ¬ v 179 := u3x0 h.g8.c1139 (neg2 b155) b7
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b94 : ¬ v 94 := u5x0 (d2257 v h) (neg2 b14) (neg2 b13) (neg2 b51) (neg2 b69)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b16 : ¬ v 16 := u4x0 h.g2.c281 (neg2 b18) (neg2 b37) (neg2 b39)
  have b15 : ¬ v 15 := u4x0 h.g2.c276 (neg2 b18) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b114 : v 114 := u4x3 (d2459 v h) b113 b112 (neg2 b110)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  exact u5x5 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b29) (neg2 b90) (neg2 b60)

theorem d2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 179 ∨ ¬ v 188 ∨ v 8 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b90 : ¬ v 90 := u4x1 h.g13.c1873 (neg2 b60) (neg2 b179) (neg2 b188)
  have b158 : ¬ v 158 := u6x1 (d2629 v h) b8 (neg2 b60) (neg2 b179) (neg2 b155) b186
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  exact u4x4 (d2468 v h) b158 (neg2 b155) b159 b157

theorem d2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 188 ∨ ¬ v 73 ∨ v 8 ∨ ¬ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u6x0 (d2680 v h) (neg2 b179) (neg2 b188) b8 (neg2 b197) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : ¬ v 61 := u4x0 h.g13.c1881 (neg2 b91) (neg2 b179) (neg2 b188)
  exact u3x3 (d2453 v h) b60 b61 b62

theorem d2682 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 208 ∨ ¬ v 178 ∨ ¬ v 14 ∨ v 209 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b95 : ¬ v 95 := u5x0 (d2175 v h) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b191 : v 191 := u7x2 (d2606 v h) (neg2 b178) (neg2 b91) (neg2 b96) (neg2 b100) (neg2 b197) (neg2 b73)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b6 : v 6 := u3x2 h.g10.c1387 (neg2 b207) (neg2 b54)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b203 : v 203 := u6x1 (d2525 v h) (neg2 b57) b134 b169 b202 (neg2 b75)
  exact u3x3 h.g9.c1350 (neg2 b203) (neg2 b54) b5

theorem d2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 8 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b209 : ¬ v 209 := u3x0 h.g10.c1402 (neg2 b155) b8
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b179 : ¬ v 179 := u5x0 (d2681 v h) (neg2 b188) (neg2 b73) b8 (neg2 b197)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b14)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b60 : v 60 := u7x0 (d2682 v h) b208 (neg2 b178) (neg2 b14) b209 (neg2 b197) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b109 : ¬ v 109 := u4x0 (d2613 v h) (neg2 b100) (neg2 b197) (neg2 b73)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  exact u5x5 (d2620 v h) (neg2 b225) (neg2 b201) (neg2 b100) (neg2 b155) (neg2 b73)

theorem d2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 8 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b188 : ¬ v 188 := u4x0 (d2683 v h) b8 (neg2 b197) (neg2 b73)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b245 : ¬ v 245 := u4x0 (d2617 v h) (neg2 b201) (neg2 b32) (neg2 b197)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b225 : ¬ v 225 := u5x0 (d2620 v h) (neg2 b201) (neg2 b100) (neg2 b155) (neg2 b73)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b109 : ¬ v 109 := u4x0 (d2613 v h) (neg2 b100) (neg2 b197) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b61 : ¬ v 61 := u4x0 h.g13.c1879 (neg2 b91) (neg2 b178) (neg2 b187)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b13) (neg2 b22)
  have b170 : ¬ v 170 := u3x1 h.g9.c1277 (neg2 b197) b28
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b157 : ¬ v 157 := u3x0 h.g7.c988 (neg2 b73) b39
  exact u4x4 (d2468 v h) b158 (neg2 b155) b159 b157

theorem d2685 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b188 : ¬ v 188 := u4x0 (d2683 v h) b8 (neg2 b197) (neg2 b73)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b178 : ¬ v 178 := u4x0 (d2684 v h) b8 (neg2 b197) (neg2 b73)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b61 : ¬ v 61 := u4x0 h.g13.c1880 (neg2 b91) (neg2 b179) (neg2 b187)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b26)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  exact u3x3 h.g7.c988 (neg2 b157) (neg2 b73) b39

theorem d2686 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 179 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b8 : v 8 := u3x0 (d2685 v h) (neg2 b197) (neg2 b73)
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b10 : ¬ v 10 := u4x3 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b76 : ¬ v 76 := u3x1 h.g7.c1022 (neg2 b163) b10
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  exact u2x2 (d2454 v h) b90 b91

theorem d2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b60 : ¬ v 60 := u4x0 (d2686 v h) (neg2 b179) (neg2 b197) (neg2 b73)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b29 : ¬ v 29 := u6x1 (d2627 v h) b60 (neg2 b179) (neg2 b32) (neg2 b155) b186
  exact u3x3 h.g9.c1317 (neg2 b201) (neg2 b140) b29

theorem d2688 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b179 : ¬ v 179 := u3x0 (d2687 v h) (neg2 b197) (neg2 b73)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b8 : v 8 := u3x0 (d2685 v h) (neg2 b197) (neg2 b73)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b225 : ¬ v 225 := u5x0 (d2620 v h) (neg2 b201) (neg2 b100) (neg2 b155) (neg2 b73)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 201 ∨ ¬ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g9.c1273 (neg2 b197) (neg2 b145)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 53 ∨ v 208 ∨ ¬ v 44 ∨ ¬ v 10 ∨ ¬ v 76 ∨ v 167 ∨ ¬ v 26 ∨ ¬ v 104 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x0 h.g1.c156 (neg2 b10) (neg2 b23) (neg2 b26)
  have b47 : ¬ v 47 := u4x3 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b44)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d2691 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 201 ∨ ¬ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g9.c1276 (neg2 b197) (neg2 b165)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d2692 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 86 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29) (neg2 b31)

theorem d2693 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b135 : v 135 := u3x0 (d2656 v h) (neg2 b197) (neg2 b73)
  have b99 : ¬ v 99 := u3x0 (d2677 v h) (neg2 b197) (neg2 b73)
  have b8 : v 8 := u3x0 (d2685 v h) (neg2 b197) (neg2 b73)
  have b179 : ¬ v 179 := u3x0 (d2687 v h) (neg2 b197) (neg2 b73)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b60 : v 60 := u3x0 (d2688 v h) (neg2 b197) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b109 : ¬ v 109 := u4x0 (d2613 v h) (neg2 b100) (neg2 b197) (neg2 b73)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b245 : ¬ v 245 := u4x0 (d2617 v h) (neg2 b201) (neg2 b32) (neg2 b197)
  have b225 : ¬ v 225 := u5x0 (d2620 v h) (neg2 b201) (neg2 b100) (neg2 b155) (neg2 b73)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b162 : ¬ v 162 := u4x1 (d2624 v h) (neg2 b60) (neg2 b107) (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b33 : ¬ v 33 := u4x3 h.g1.c184 (neg2 b8) (neg2 b10) (neg2 b32)
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b3 : ¬ v 3 := u4x0 h.g1.c151 (neg2 b10) (neg2 b22) (neg2 b26)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  have b145 : ¬ v 145 := u5x0 (d2689 v h) (neg2 b29) (neg2 b22) (neg2 b201) (neg2 b197)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b165 : ¬ v 165 := u5x0 (d2691 v h) (neg2 b29) (neg2 b22) (neg2 b201) (neg2 b197)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b96 : ¬ v 96 := u5x0 (d2692 v h) (neg2 b29) (neg2 b22) (neg2 b86) (neg2 b85)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  exact u4x4 h.g2.c217 (neg2 b4) (neg2 b6) (neg2 b44) (neg2 b45)

theorem d2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 160 ∨ v 165 ∨ v 209 ∨ ¬ v 77 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 100 ∨ v 164 ∨ ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b19 : v 19 := u3x2 h.g7.c1023 (neg2 b163) (neg2 b77)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b3 : ¬ v 3 := u4x0 h.g1.c151 (neg2 b10) (neg2 b22) (neg2 b26)
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 165 ∨ v 209 ∨ ¬ v 95 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 100 ∨ v 164 ∨ ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b36 : ¬ v 36 := u14x0 (d2694 v h) (neg2 b160) b165 b209 (neg2 b77) (neg2 b55) (neg2 b32) (neg2 b100) b164 (neg2 b26) (neg2 b22) (neg2 b29) (neg2 b105) (neg2 b73)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b187 : ¬ v 187 := u3x0 h.g8.c1170 (neg2 b55) b8
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2696 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 56 ∨ v 213 ∨ v 209 ∨ ¬ v 95 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b14 : v 14 := u3x2 h.g10.c1397 (neg2 b208) (neg2 b135)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b21 : ¬ v 21 := u4x3 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15)
  exact u3x3 h.g10.c1434 (neg2 b212) (neg2 b135) b21

theorem d2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 76 ∨ ¬ v 1 ∨ ¬ v 13 ∨ v 209 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 135 ∨ ¬ v 29 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b208 : ¬ v 208 := u3x0 h.g10.c1397 (neg2 b135) b14
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d2698 (v : Nat → Prop) (h : Inputs v) : v 165 ∨ v 209 ∨ ¬ v 95 ∨ ¬ v 195 ∨ ¬ v 32 ∨ ¬ v 100 ∨ v 164 ∨ ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : ¬ v 165 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b160 : ¬ v 160 := u14x0 (d2695 v h) b165 b209 (neg2 b95) (neg2 b55) (neg2 b32) (neg2 b100) b164 (neg2 b26) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b60 : v 60 := u12x0 (d2696 v h) (neg2 b56) b213 b209 (neg2 b95) (neg2 b55) (neg2 b32) (neg2 b26) (neg2 b22) (neg2 b135) (neg2 b29) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : ¬ v 3 := u10x0 (d2697 v h) (neg2 b76) (neg2 b1) (neg2 b13) b209 (neg2 b55) (neg2 b32) (neg2 b135) (neg2 b29) b206
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 165 ∨ ¬ v 195 ∨ ¬ v 86 ∨ ¬ v 22 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29)
  exact u3x3 h.g7.c1064 (neg2 b169) (neg2 b86) b34

theorem d2700 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 207 ∨ ¬ v 165 ∨ v 209 ∨ ¬ v 86 ∨ ¬ v 248 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b169 : ¬ v 169 := u3x0 h.g7.c1064 (neg2 b86) b34
  have b130 : ¬ v 130 := u3x1 h.g12.c1777 (neg2 b248) b34
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b76 : ¬ v 76 := u5x0 h.g10.c1368 b206 b207 b208 b209
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  exact u4x4 h.g3.c421 (neg2 b36) (neg2 b37) (neg2 b43) (neg2 b44)

theorem d2701 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ ¬ v 95 ∨ ¬ v 100 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b165 : v 165 := u13x0 (d2698 v h) b209 (neg2 b95) (neg2 b195) (neg2 b32) (neg2 b100) b164 (neg2 b26) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b57 : ¬ v 57 := u6x0 (d2699 v h) (neg2 b165) (neg2 b195) (neg2 b86) (neg2 b22) (neg2 b29)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b34 : v 34 := u7x0 (d2700 v h) b207 (neg2 b165) b209 (neg2 b86) (neg2 b248) (neg2 b73)
  have b27 : ¬ v 27 := u4x1 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b169 : ¬ v 169 := u3x0 h.g7.c1063 (neg2 b85) b27
  have b130 : ¬ v 130 := u3x1 h.g12.c1740 (neg2 b244) b27
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b76 : ¬ v 76 := u5x0 h.g10.c1368 b206 b207 b208 b209
  have b36 : ¬ v 36 := u4x2 h.g3.c383 (neg2 b29) (neg2 b34) (neg2 b41)
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b90 : v 90 := u2x0 (d2454 v h) b91
  exact u2x2 (d2286 v h) (neg2 b90) b60

theorem d2702 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 165 ∨ v 62 ∨ ¬ v 77 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b27 : ¬ v 27 := u4x1 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b169 : ¬ v 169 := u3x0 h.g7.c1063 (neg2 b85) b27
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b36 : ¬ v 36 := u4x2 h.g3.c383 (neg2 b29) (neg2 b34) (neg2 b41)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b12 : ¬ v 12 := u4x1 h.g1.c173 (neg2 b3) (neg2 b29) (neg2 b34)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b187 : ¬ v 187 := u3x0 h.g8.c1170 (neg2 b55) b8
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2703 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 91 ∨ ¬ v 213 ∨ ¬ v 95 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b187 : ¬ v 187 := u3x0 h.g8.c1170 (neg2 b55) b8
  have b115 : ¬ v 115 := u3x1 h.g12.c1774 (neg2 b248) b31
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b150 : ¬ v 150 := u3x1 h.g10.c1438 (neg2 b213) b17
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u2x2 h.g8.c1226 (neg2 b193) b150

theorem d2704 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 213 ∨ ¬ v 167 ∨ ¬ v 95 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b60 : v 60 := u9x0 (d2703 v h) (neg2 b91) (neg2 b213) (neg2 b95) (neg2 b55) (neg2 b32) (neg2 b248) (neg2 b29) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b1 : ¬ v 1 := u4x1 (d2513 v h) (neg2 b73) (neg2 b167) (neg2 b60)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b3 : v 3 := u3x2 h.g5.c670 (neg2 b108) (neg2 b76)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36) (neg2 b38)

theorem d2705 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 100 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b209 : v 209 := u12x0 (d2701 v h) (neg2 b95) (neg2 b100) (neg2 b26) (neg2 b85) (neg2 b86) (neg2 b244) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b57 : ¬ v 57 := u6x0 (d2699 v h) (neg2 b165) (neg2 b195) (neg2 b86) (neg2 b22) (neg2 b29)
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b34 : ¬ v 34 := u11x0 (d2702 v h) (neg2 b165) b62 (neg2 b77) (neg2 b55) (neg2 b32) (neg2 b85) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b73)
  have b169 : ¬ v 169 := u3x0 h.g7.c1064 (neg2 b86) b34
  have b130 : ¬ v 130 := u3x1 h.g12.c1777 (neg2 b248) b34
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b91 : ¬ v 91 := u11x0 (d2704 v h) (neg2 b213) (neg2 b167) (neg2 b95) (neg2 b55) (neg2 b32) (neg2 b100) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  exact u4x4 h.g3.c421 (neg2 b36) (neg2 b37) (neg2 b43) (neg2 b44)

theorem d2706 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d2707 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 104 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b96 : ¬ v 96 := u5x0 (d2692 v h) (neg2 b29) (neg2 b22) (neg2 b86) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u11x1 (d2705 v h) (neg2 b95) (neg2 b26) (neg2 b85) (neg2 b86) (neg2 b244) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b38 : ¬ v 38 := u4x3 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b36)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29)
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b5 : ¬ v 5 := u4x1 h.g0.c44 (neg2 b1) (neg2 b22) (neg2 b24)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 213 ∨ v 199 ∨ ¬ v 23 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b160 : ¬ v 160 := u3x1 h.g10.c1440 (neg2 b213) b19
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 104 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u8x0 (d2707 v h) (neg2 b104) (neg2 b244) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29)
  have b115 : ¬ v 115 := u3x1 h.g12.c1774 (neg2 b248) b31
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b38 : ¬ v 38 := u4x3 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b36)
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b15 : ¬ v 15 := u4x0 h.g2.c232 (neg2 b16) (neg2 b22) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b26 : ¬ v 26 := u9x0 (d2708 v h) (neg2 b213) b199 (neg2 b23) (neg2 b16) (neg2 b22) (neg2 b248) (neg2 b29) b198
  have b125 : ¬ v 125 := u3x1 h.g12.c1739 (neg2 b244) b26
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2710 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : ¬ v 85 := u8x0 (d2707 v h) (neg2 b104) (neg2 b244) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b91 : ¬ v 91 := u8x0 (d2709 v h) (neg2 b104) (neg2 b244) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2711 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u3x1 (d2263 v h) b104 (neg2 b135)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d2712 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 60 ∨ v 187 ∨ ¬ v 16 ∨ v 200 ∨ v 113 ∨ ¬ v 77 ∨ v 25 ∨ ¬ v 100 ∨ v 23 ∨ v 244 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b2 : ¬ v 2 := u4x1 h.g0.c85 (neg2 b1) (neg2 b36) (neg2 b37)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b196 : v 196 := u8x3 (d2395 v h) b23 b113 b112 b244 b25 (neg2 b51) (neg2 b85)
  exact u4x4 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b196) (neg2 b199)

theorem d2713 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 187 ∨ v 23 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b78 : ¬ v 78 := u3x1 h.g4.c511 (neg2 b91) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b96 : ¬ v 96 := u5x0 (d2692 v h) (neg2 b29) (neg2 b22) (neg2 b86) (neg2 b85)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b244 : ¬ v 244 := u7x1 (d2710 v h) (neg2 b104) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b37 : ¬ v 37 := u15x0 (d2712 v h) (neg2 b60) b187 (neg2 b16) b200 b113 (neg2 b77) b25 (neg2 b100) b23 b244 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b13) (neg2 b22)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b196 : ¬ v 196 := u3x0 h.g9.c1270 (neg2 b135) b28
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b112 : v 112 := u8x2 (d2395 v h) b23 b113 b196 b244 b25 (neg2 b51) (neg2 b85)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b2 : v 2 := u3x2 h.g5.c693 (neg2 b112) (neg2 b51)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d2714 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ v 23 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b78 : ¬ v 78 := u3x1 h.g4.c511 (neg2 b91) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b96 : ¬ v 96 := u5x0 (d2692 v h) (neg2 b29) (neg2 b22) (neg2 b86) (neg2 b85)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b244 : ¬ v 244 := u7x1 (d2710 v h) (neg2 b104) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b60 : ¬ v 60 := u9x0 (d2713 v h) b187 b23 (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b115 : ¬ v 115 := u3x1 h.g12.c1774 (neg2 b248) b31
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d2715 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b244 : ¬ v 244 := u7x1 (d2710 v h) (neg2 b104) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b78 : ¬ v 78 := u3x1 h.g4.c511 (neg2 b91) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b187 : v 187 := u8x0 (d2714 v h) b23 (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b28) (neg2 b29)
  exact u3x3 h.g9.c1322 (neg2 b201) (neg2 b170) b35

theorem d2716 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 199 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b96 : ¬ v 96 := u5x0 (d2692 v h) (neg2 b29) (neg2 b22) (neg2 b86) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b15 : ¬ v 15 := u4x0 h.g2.c232 (neg2 b16) (neg2 b22) (neg2 b23)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b40 : v 40 := u3x2 h.g7.c1019 (neg2 b162) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u4x4 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36) (neg2 b40)

theorem d2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 213 ∨ ¬ v 209 ∨ ¬ v 18 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : v 23 := u7x0 (d2715 v h) (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b30 : ¬ v 30 := u4x3 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b85 : ¬ v 85 := u8x0 (d2716 v h) b199 (neg2 b23) (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b73)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b37 : ¬ v 37 := u4x3 h.g3.c337 (neg2 b22) (neg2 b23) (neg2 b36)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b38 : ¬ v 38 := u4x3 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b36)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b15 : ¬ v 15 := u4x0 h.g2.c232 (neg2 b16) (neg2 b22) (neg2 b23)
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b140 : ¬ v 140 := u3x1 h.g10.c1399 (neg2 b209) b3
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b160 : ¬ v 160 := u5x0 (d2717 v h) (neg2 b213) (neg2 b209) (neg2 b18) (neg2 b8)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  exact u4x4 h.g0.c83 (neg2 b9) (neg2 b13) (neg2 b33) (neg2 b35)

theorem d2719 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 145 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : ¬ v 30 := u4x3 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b15 : ¬ v 15 := u4x0 h.g2.c232 (neg2 b16) (neg2 b22) (neg2 b23)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : ¬ v 37 := u4x3 h.g3.c337 (neg2 b22) (neg2 b23) (neg2 b36)
  have b147 : ¬ v 147 := u3x0 h.g6.c926 (neg2 b73) b37
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b253 : ¬ v 253 := u3x0 h.g12.c1818 (neg2 b145) b37
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b43 : ¬ v 43 := u4x2 h.g3.c358 (neg2 b22) (neg2 b23) (neg2 b44)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b13) (neg2 b22)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b196 : ¬ v 196 := u3x0 h.g9.c1270 (neg2 b135) b28
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b23 : v 23 := u7x0 (d2715 v h) (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b30 : ¬ v 30 := u4x3 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29)
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b53 : ¬ v 53 := u7x0 (d2718 v h) (neg2 b91) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b77 : ¬ v 77 := u9x0 (d2719 v h) (neg2 b145) (neg2 b23) (neg2 b91) (neg2 b22) (neg2 b135) (neg2 b29) (neg2 b105) (neg2 b73)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b85 : ¬ v 85 := u5x4 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b22) (neg2 b86)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  exact u2x2 h.g4.c595 (neg2 b100) b85

theorem d2721 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b244 : ¬ v 244 := u7x1 (d2710 v h) (neg2 b104) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : ¬ v 91 := u6x0 (d2720 v h) (neg2 b22) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b245 : ¬ v 245 := u3x0 h.g12.c1743 (neg2 b145) b23
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b78 : ¬ v 78 := u3x1 h.g6.c931 (neg2 b148) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2722 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 148 ∨ v 201 ∨ ¬ v 145 ∨ ¬ v 55 ∨ v 244 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b245 : ¬ v 245 := u3x0 h.g12.c1743 (neg2 b145) b23
  have b78 : ¬ v 78 := u3x1 h.g6.c931 (neg2 b148) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2723 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 90 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b209 : ¬ v 209 := u3x0 h.g10.c1400 (neg2 b145) b4
  have b207 : ¬ v 207 := u2x0 h.g10.c1384 (neg2 b69)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b34 : v 34 := u7x0 (d2700 v h) b207 (neg2 b165) b209 (neg2 b86) (neg2 b248) (neg2 b73)
  exact u4x4 h.g1.c173 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b23 : v 23 := u8x0 (d2722 v h) (neg2 b148) b201 (neg2 b145) (neg2 b55) b244 (neg2 b135) (neg2 b73)
  have b165 : ¬ v 165 := u5x0 (d2723 v h) (neg2 b90) (neg2 b248) (neg2 b29) (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b85 : ¬ v 85 := u3x1 h.g5.c679 (neg2 b109) b22
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b42 : ¬ v 42 := u4x3 h.g0.c95 (neg2 b2) (neg2 b13) (neg2 b37)
  have b28 : ¬ v 28 := u4x3 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  exact u3x3 h.g7.c1087 (neg2 b173) (neg2 b78) b28

theorem d2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 201 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 23 ∨ ¬ v 107 ∨ ¬ v 26 ∨ ¬ v 91 ∨ ¬ v 135 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b4 : v 4 := u3x2 h.g6.c929 (neg2 b148) (neg2 b76)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b2 : ¬ v 2 := u4x0 h.g0.c11 (neg2 b13) (neg2 b4) (neg2 b14)
  have b49 : ¬ v 49 := u4x3 h.g2.c221 (neg2 b4) (neg2 b14) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b44)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b228 : ¬ v 228 := u3x0 h.g11.c1583 (neg2 b135) b49
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b56 : ¬ v 56 := u3x1 h.g11.c1575 (neg2 b227) b47
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  exact u3x3 h.g9.c1315 (neg2 b200) (neg2 b135) b35

theorem d2726 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 137 ∨ ¬ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b1 : ¬ v 1 := u4x0 h.g1.c111 (neg2 b13) (neg2 b43) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g2.c216 (neg2 b14) (neg2 b43) (neg2 b49)
  have b51 : ¬ v 51 := u3x1 h.g5.c662 (neg2 b107) b1
  have b60 : v 60 := u2x0 (d2511 v h) b3
  exact u2x2 h.g3.c460 (neg2 b60) b51

theorem d2727 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 189 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b99 : ¬ v 99 := u4x1 h.g13.c2030 (neg2 b91) (neg2 b189) (neg2 b195)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b23 : v 23 := u3x2 h.g12.c1743 (neg2 b245) (neg2 b145)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b14 : v 14 := u3x2 h.g8.c1187 (neg2 b189) (neg2 b170)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b74 : ¬ v 74 := u5x0 (d2726 v h) (neg2 b13) (neg2 b14) (neg2 b137) (neg2 b107)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b47 : ¬ v 47 := u4x3 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b44)
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b4 : v 4 := u3x2 h.g6.c929 (neg2 b148) (neg2 b76)
  have b201 : v 201 := u11x1 (d2725 v h) (neg2 b148) (neg2 b13) (neg2 b14) (neg2 b23) (neg2 b107) (neg2 b26) (neg2 b91) (neg2 b135) (neg2 b29) (neg2 b73)
  have b10 : ¬ v 10 := u4x1 h.g1.c156 (neg2 b4) (neg2 b23) (neg2 b26)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u3x3 h.g8.c1185 (neg2 b189) (neg2 b160) b10

theorem d2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 147 ∨ ¬ v 37 ∨ ¬ v 225 ∨ ¬ v 85 ∨ ¬ v 189 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b42 : v 42 := u3x2 h.g11.c1553 (neg2 b225) (neg2 b170)
  have b14 : v 14 := u3x2 h.g8.c1187 (neg2 b189) (neg2 b170)
  have b4 : ¬ v 4 := u4x0 h.g1.c200 (neg2 b14) (neg2 b37) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c210 (neg2 b12) (neg2 b14) (neg2 b42)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b167 : ¬ v 167 := u3x0 h.g7.c1050 (neg2 b73) b41
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  exact u4x4 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b30) (neg2 b34)

theorem d2729 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 189 ∨ ¬ v 76 ∨ ¬ v 55 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b10 : ¬ v 10 := u4x0 h.g1.c167 (neg2 b14) (neg2 b26) (neg2 b28)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  exact u2x2 h.g9.c1316 (neg2 b201) b160

theorem d2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b99 : ¬ v 99 := u4x1 h.g13.c2030 (neg2 b91) (neg2 b189) (neg2 b195)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b80 : v 80 := u6x0 (d2727 v h) (neg2 b189) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b243 : ¬ v 243 := u8x0 (d2729 v h) (neg2 b26) (neg2 b32) (neg2 b189) (neg2 b76) (neg2 b55) (neg2 b135) (neg2 b73)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b23 : v 23 := u3x2 h.g12.c1743 (neg2 b245) (neg2 b145)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b147 : v 147 := u9x1 (d2728 v h) (neg2 b170) (neg2 b37) (neg2 b225) (neg2 b85) (neg2 b189) (neg2 b76) (neg2 b86) (neg2 b73)
  have b41 : ¬ v 41 := u4x3 h.g3.c346 (neg2 b23) (neg2 b27) (neg2 b37)
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b167 : ¬ v 167 := u3x0 h.g7.c1050 (neg2 b73) b41
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  exact u3x3 h.g13.c1847 (neg2 b256) (neg2 b105) b43

theorem d2732 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 37 ∨ ¬ v 13 ∨ ¬ v 170 ∨ ¬ v 91 ∨ ¬ v 29 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b36 : ¬ v 36 := u4x2 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b37)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b30) (neg2 b43)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  exact u4x4 h.g0.c95 (neg2 b2) (neg2 b13) (neg2 b37) (neg2 b42)

theorem d2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 37 ∨ ¬ v 245 ∨ ¬ v 32 ∨ v 109 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b30 : ¬ v 30 := u8x0 (d2732 v h) (neg2 b43) (neg2 b37) (neg2 b13) (neg2 b170) (neg2 b91) (neg2 b29) (neg2 b73)
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b8 : v 8 := u3x2 h.g8.c1170 (neg2 b187) (neg2 b55)
  have b61 : ¬ v 61 := u4x0 h.g13.c1879 (neg2 b91) (neg2 b178) (neg2 b187)
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b44 : ¬ v 44 := u4x3 h.g3.c421 (neg2 b36) (neg2 b37) (neg2 b43)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d2734 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 245 ∨ ¬ v 32 ∨ v 109 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b8 : v 8 := u3x2 h.g8.c1170 (neg2 b187) (neg2 b55)
  have b61 : ¬ v 61 := u4x0 h.g13.c1879 (neg2 b91) (neg2 b178) (neg2 b187)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2735 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 245 ∨ ¬ v 32 ∨ v 109 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : v 30 := u8x0 (d2734 v h) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b43 : ¬ v 43 := u9x0 (d2733 v h) (neg2 b37) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b36 : ¬ v 36 := u4x2 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b37)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b81 : ¬ v 81 := u3x1 h.g4.c474 (neg2 b61) b43
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b42 : ¬ v 42 := u4x3 h.g0.c95 (neg2 b2) (neg2 b13) (neg2 b37)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  exact u3x3 h.g7.c1082 (neg2 b172) (neg2 b73) b42

theorem d2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 245 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b37 : ¬ v 37 := u8x0 (d2735 v h) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b30 : v 30 := u8x0 (d2734 v h) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b1 : ¬ v 1 := u4x0 h.g0.c64 (neg2 b2) (neg2 b29) (neg2 b30)
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b203 : ¬ v 203 := u3x0 h.g9.c1351 (neg2 b55) b7
  have b95 : ¬ v 95 := u5x0 (d2175 v h) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)
  have b74 : ¬ v 74 := u5x0 (d2726 v h) (neg2 b13) (neg2 b14) (neg2 b137) (neg2 b107)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b34 : ¬ v 34 := u4x3 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31)
  exact u3x3 h.g7.c1064 (neg2 b169) (neg2 b86) b34

theorem d2737 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b30 : v 30 := u8x0 (d2734 v h) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b37 : ¬ v 37 := u8x0 (d2735 v h) (neg2 b245) (neg2 b32) b109 (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b61 : ¬ v 61 := u8x0 (d2736 v h) (neg2 b245) (neg2 b32) (neg2 b85) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  have b2 : ¬ v 2 := u4x1 h.g0.c64 (neg2 b1) (neg2 b29) (neg2 b30)
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b3 : ¬ v 3 := u4x2 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b14)
  have b10 : v 10 := u3x2 h.g8.c1171 (neg2 b187) (neg2 b56)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b23 : ¬ v 23 := u10x0 (d2690 v h) (neg2 b53) b208 (neg2 b44) (neg2 b10) (neg2 b76) b167 (neg2 b26) (neg2 b104) b206
  exact u3x3 h.g9.c1259 (neg2 b195) (neg2 b53) b23

theorem d2738 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b245 : ¬ v 245 := u7x0 (d2737 v h) (neg2 b32) (neg2 b85) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b8 : ¬ v 8 := u4x0 h.g1.c165 (neg2 b14) (neg2 b25) (neg2 b28)
  have b10 : ¬ v 10 := u4x0 h.g1.c167 (neg2 b14) (neg2 b26) (neg2 b28)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b187 : ¬ v 187 := u3x0 h.g8.c1170 (neg2 b55) b8
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b30 : v 30 := u3x2 h.g12.c1773 (neg2 b248) (neg2 b110)
  have b4 : ¬ v 4 := u4x1 h.g1.c169 (neg2 b3) (neg2 b29) (neg2 b30)
  exact u3x3 h.g10.c1393 (neg2 b208) (neg2 b110) b4

theorem d2739 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b32 : ¬ v 32 := u6x0 (d2738 v h) (neg2 b85) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b100 : ¬ v 100 := u3x0 h.g4.c599 (neg2 b86) b32
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b108 : ¬ v 108 := u4x0 (d2661 v h) (neg2 b76) (neg2 b36) (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b165 : v 165 := u2x1 h.g10.c1472 (neg2 b217)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b28 : v 28 := u3x2 h.g11.c1478 (neg2 b217) (neg2 b170)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b35 : ¬ v 35 := u4x3 h.g3.c336 (neg2 b27) (neg2 b28) (neg2 b34)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2740 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 211 ∨ ¬ v 217 ∨ ¬ v 16 ∨ ¬ v 77 ∨ ¬ v 23 ∨ ¬ v 135 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u3x2 h.g11.c1478 (neg2 b217) (neg2 b170)
  have b21 : ¬ v 21 := u4x1 h.g2.c242 (neg2 b16) (neg2 b23) (neg2 b28)
  have b212 : ¬ v 212 := u3x0 h.g10.c1434 (neg2 b135) b21
  have b213 : ¬ v 213 := u3x0 h.g10.c1441 (neg2 b170) b21
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b22 : ¬ v 22 := u5x0 (d2721 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b90 : ¬ v 90 := u5x0 (d2724 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b189 : ¬ v 189 := u5x0 (d2730 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b85 : ¬ v 85 := u5x0 (d2739 v h) (neg2 b248) (neg2 b29) (neg2 b105) (neg2 b73)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b108 : ¬ v 108 := u4x0 (d2661 v h) (neg2 b76) (neg2 b36) (neg2 b99)
  have b188 : ¬ v 188 := u4x2 h.g13.c2029 (neg2 b91) (neg2 b99) (neg2 b195)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b195)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b165 : v 165 := u2x1 h.g10.c1472 (neg2 b217)
  have b140 : ¬ v 140 := u3x1 h.g10.c1473 (neg2 b217) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b170 : ¬ v 170 := u8x0 (d2740 v h) b211 (neg2 b217) (neg2 b16) (neg2 b77) (neg2 b23) (neg2 b135) b210
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b11 : ¬ v 11 := u4x1 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b130 : ¬ v 130 := u3x1 h.g8.c1134 (neg2 b178) b11
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b160 : ¬ v 160 := u5x0 (d2717 v h) (neg2 b213) (neg2 b209) (neg2 b18) (neg2 b8)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b31 : v 31 := u3x2 h.g9.c1305 (neg2 b199) (neg2 b54)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2742 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 24 ∨ ¬ v 78 ∨ ¬ v 38 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  exact u4x4 h.g3.c343 (neg2 b23) (neg2 b24) (neg2 b37) (neg2 b38)

theorem d2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 80 ∨ v 109 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b91 : ¬ v 91 := u5x0 (d2742 v h) (neg2 b24) (neg2 b78) (neg2 b38) (neg2 b80)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b22 : ¬ v 22 := u4x0 h.g3.c338 (neg2 b24) (neg2 b36) (neg2 b38)
  exact u3x3 h.g5.c672 (neg2 b108) (neg2 b78) b22

theorem d2744 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 38 ∨ ¬ v 77 ∨ v 170 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b6 : ¬ v 6 := u4x1 h.g1.c191 (neg2 b3) (neg2 b36) (neg2 b38)
  have b31 : ¬ v 31 := u4x1 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b17 : ¬ v 17 := u4x1 h.g2.c275 (neg2 b15) (neg2 b36) (neg2 b38)
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d2745 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 138 ∨ v 170 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b90 : ¬ v 90 := u8x0 (d2744 v h) (neg2 b38) (neg2 b77) b170 (neg2 b86) (neg2 b29) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b75 : ¬ v 75 := u4x0 (d2178 v h) (neg2 b95) (neg2 b76) (neg2 b138)
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b31 : ¬ v 31 := u4x1 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b3 : ¬ v 3 := u4x0 h.g1.c191 (neg2 b6) (neg2 b36) (neg2 b38)
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b53 : ¬ v 53 := u3x1 h.g12.c1766 (neg2 b247) b30
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  exact u4x4 h.g1.c147 (neg2 b12) (neg2 b14) (neg2 b20) (neg2 b21)

theorem d2746 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 135 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b95 : ¬ v 95 := u7x0 (d2745 v h) (neg2 b138) b170 (neg2 b86) (neg2 b29) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b193 : v 193 := u5x1 (d2186 v h) b21 b190 (neg2 b58) (neg2 b135)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  exact u4x4 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193) (neg2 b195)

theorem d2747 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 193 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b21 : v 21 := u5x0 (d2186 v h) b193 b190 (neg2 b58) (neg2 b135)
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b26) (neg2 b28)

theorem d2748 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b62 : ¬ v 62 := u3x0 h.g4.c478 (neg2 b85) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b140 : ¬ v 140 := u3x1 h.g12.c1742 (neg2 b245) b22
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b58 : ¬ v 58 := u6x0 (d2747 v h) b193 (neg2 b26) (neg2 b19) (neg2 b135) (neg2 b73)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b160 : ¬ v 160 := u3x1 h.g12.c1783 (neg2 b249) b33
  have b145 : ¬ v 145 := u4x0 (d2495 v h) (neg2 b249) (neg2 b245) (neg2 b96)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b51 : ¬ v 51 := u9x0 (d2500 v h) b189 b225 b209 b201 b197 (neg2 b29) b179 (neg2 b96)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  exact u13x13 (d2502 v h) (neg2 b178) b196 (neg2 b105) b8 (neg2 b91) (neg2 b61) b189 b225 b209 b197 b109 (neg2 b29) (neg2 b86)

theorem d2752 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 91 ∨ v 193 ∨ ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b21 : v 21 := u3x2 h.g8.c1225 (neg2 b192) (neg2 b135)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2753 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 19 ∨ ¬ v 53 ∨ ¬ v 16 ∨ v 193 ∨ ¬ v 29 ∨ ¬ v 105 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b191 : ¬ v 191 := u3x0 h.g8.c1216 (neg2 b56) b19
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u3x3 h.g8.c1220 (neg2 b192) (neg2 b105) b15

theorem d2760 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 170 ∨ v 187 ∨ ¬ v 135 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b188 : ¬ v 188 := u3x0 h.g8.c1180 (neg2 b135) b14
  have b189 : ¬ v 189 := u3x0 h.g8.c1187 (neg2 b170) b14
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 90 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b170 : v 170 := u5x0 (d2746 v h) (neg2 b135) (neg2 b29) (neg2 b105) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b14 : v 14 := u5x0 (d2760 v h) (neg2 b170) b187 (neg2 b135) b186
  have b35 : ¬ v 35 := u4x3 h.g1.c174 (neg2 b3) (neg2 b14) (neg2 b29)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b225 : ¬ v 225 := u3x0 h.g11.c1553 (neg2 b170) b42
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b58 : ¬ v 58 := u3x1 h.g9.c1308 (neg2 b199) b35
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b145 : ¬ v 145 := u3x1 h.g12.c1780 (neg2 b249) b30
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 225 ∨ ¬ v 36 ∨ ¬ v 3 ∨ v 187 ∨ ¬ v 135 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u5x0 (d2760 v h) (neg2 b170) b187 (neg2 b135) b186
  have b42 : v 42 := u3x2 h.g11.c1553 (neg2 b225) (neg2 b170)
  exact u4x4 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36) (neg2 b42)

theorem d2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 138 ∨ ¬ v 28 ∨ ¬ v 247 ∨ v 245 ∨ ¬ v 108 ∨ v 200 ∨ v 98 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 104 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b78 : ¬ v 78 := u3x1 h.g5.c672 (neg2 b108) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x2 h.g12.c1768 (neg2 b247) (neg2 b55)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b10 : ¬ v 10 := u4x0 h.g1.c167 (neg2 b14) (neg2 b26) (neg2 b28)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b49 : v 49 := u3x2 h.g6.c861 (neg2 b138) (neg2 b81)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  exact u4x4 h.g2.c216 (neg2 b3) (neg2 b14) (neg2 b43) (neg2 b49)

theorem d2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 189 ∨ ¬ v 225 ∨ ¬ v 36 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g8.c1185 (neg2 b189) (neg2 b160)
  have b40 : v 40 := u3x2 h.g11.c1552 (neg2 b225) (neg2 b160)
  exact u4x4 h.g1.c193 (neg2 b3) (neg2 b10) (neg2 b36) (neg2 b40)

theorem d2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b29 : ¬ v 29 := u5x0 (d2761 v h) (neg2 b90) (neg2 b135) (neg2 b105) (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b170 : ¬ v 170 := u7x0 (d2762 v h) (neg2 b225) (neg2 b36) (neg2 b3) b187 (neg2 b135) b186
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b14 : ¬ v 14 := u13x0 (d2763 v h) (neg2 b138) (neg2 b28) (neg2 b247) b245 (neg2 b108) b200 b98 (neg2 b3) (neg2 b69) (neg2 b104) (neg2 b105) (neg2 b73)
  have b188 : ¬ v 188 := u3x0 h.g8.c1180 (neg2 b135) b14
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b41 : ¬ v 41 := u4x3 h.g1.c194 (neg2 b3) (neg2 b12) (neg2 b36)
  have b167 : ¬ v 167 := u3x0 h.g7.c1050 (neg2 b73) b41
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b160 : ¬ v 160 := u5x0 (d2764 v h) (neg2 b189) (neg2 b225) (neg2 b36) (neg2 b3)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b28) (neg2 b34) (neg2 b35)
  have b85 : ¬ v 85 := u3x1 h.g7.c1063 (neg2 b169) b27
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : ¬ v 95 := u6x1 (d2743 v h) (neg2 b78) (neg2 b80) b109 (neg2 b105) (neg2 b73)
  exact u3x3 (d2455 v h) b95 b96 b94

theorem d2766 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 201 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b29 : ¬ v 29 := u5x2 (d2746 v h) b170 (neg2 b135) (neg2 b105) (neg2 b73)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b28) (neg2 b33) (neg2 b35)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b195 : ¬ v 195 := u3x0 h.g9.c1261 (neg2 b56) b26
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  exact u3x3 h.g9.c1265 (neg2 b196) (neg2 b105) b22

theorem d2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 187 ∨ ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b14 : v 14 := u5x0 (d2760 v h) (neg2 b170) b187 (neg2 b135) b186
  have b225 : ¬ v 225 := u7x1 (d2762 v h) (neg2 b170) (neg2 b36) (neg2 b3) b187 (neg2 b135) b186
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b248 : ¬ v 248 := u4x0 (d2741 v h) (neg2 b29) (neg2 b105) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2748 v h) (neg2 b135) (neg2 b29) (neg2 b105) (neg2 b73)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b193 : v 193 := u7x2 (d2752 v h) b187 (neg2 b91) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  exact u3x3 h.g12.c1781 (neg2 b249) (neg2 b150) b31

theorem d2769 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 201 ∨ ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b170 : ¬ v 170 := u7x0 (d2767 v h) b187 (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b29 : ¬ v 29 := u5x2 (d2746 v h) b170 (neg2 b135) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  have b40 : v 40 := u3x2 h.g11.c1552 (neg2 b225) (neg2 b160)
  have b189 : ¬ v 189 := u5x1 (d2764 v h) (neg2 b160) (neg2 b225) (neg2 b36) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b10 : ¬ v 10 := u4x1 h.g1.c193 (neg2 b3) (neg2 b36) (neg2 b40)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b99 : ¬ v 99 := u4x1 h.g13.c2029 (neg2 b91) (neg2 b188) (neg2 b195)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b9 : ¬ v 9 := u4x1 h.g0.c93 (neg2 b2) (neg2 b37) (neg2 b40)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d2770 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 201 ∨ ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : v 187 := u7x0 (d2769 v h) (neg2 b201) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b29 : ¬ v 29 := u5x2 (d2746 v h) b170 (neg2 b135) (neg2 b105) (neg2 b73)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b40 : v 40 := u3x2 h.g11.c1552 (neg2 b225) (neg2 b160)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  have b99 : ¬ v 99 := u4x3 (d2661 v h) (neg2 b108) (neg2 b76) (neg2 b36)
  have b26 : ¬ v 26 := u4x1 h.g3.c345 (neg2 b23) (neg2 b37) (neg2 b40)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  exact u2x2 h.g4.c595 (neg2 b100) b85

theorem d2771 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 201 ∨ ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b170 : v 170 := u7x0 (d2770 v h) (neg2 b201) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b29 : ¬ v 29 := u4x2 h.g1.c174 (neg2 b3) (neg2 b14) (neg2 b35)
  have b225 : ¬ v 225 := u3x0 h.g11.c1553 (neg2 b170) b42
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b170 : v 170 := u7x0 (d2770 v h) (neg2 b201) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b14 : ¬ v 14 := u7x0 (d2771 v h) (neg2 b201) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b173 : ¬ v 173 := u3x0 h.g7.c1085 (neg2 b76) b14
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  exact u4x4 h.g3.c426 (neg2 b36) (neg2 b42) (neg2 b43) (neg2 b49)

theorem d2773 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 170 ∨ ¬ v 60 ∨ ¬ v 76 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b173 : ¬ v 173 := u3x0 h.g7.c1085 (neg2 b76) b14
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  exact u4x4 h.g3.c426 (neg2 b36) (neg2 b42) (neg2 b43) (neg2 b49)

theorem d2774 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b201 : ¬ v 201 := u6x0 (d2772 v h) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b170 : v 170 := u6x0 (d2766 v h) b201 (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b187 : v 187 := u7x1 (d2767 v h) (neg2 b170) (neg2 b60) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b14 : v 14 := u6x0 (d2773 v h) (neg2 b170) (neg2 b60) (neg2 b76) (neg2 b135) (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b225 : ¬ v 225 := u3x0 h.g11.c1553 (neg2 b170) b42
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b138 : ¬ v 138 := u3x2 (d2167 v h) (neg2 b173) (neg2 b91)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b35 : ¬ v 35 := u4x3 h.g1.c174 (neg2 b3) (neg2 b14) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g1.c193 (neg2 b3) (neg2 b36) (neg2 b40)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  exact u2x2 h.g9.c1301 (neg2 b199) b56

theorem d2775 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 14 ∨ v 201 ∨ v 60 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b13 : v 13 := u3x2 h.g7.c1084 (neg2 b173) (neg2 b75)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b95 : ¬ v 95 := u5x0 (d2175 v h) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)
  have b49 : ¬ v 49 := u4x3 h.g1.c116 (neg2 b2) (neg2 b13) (neg2 b44)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b228 : ¬ v 228 := u3x0 h.g11.c1583 (neg2 b135) b49
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b29 : ¬ v 29 := u5x2 (d2748 v h) (neg2 b96) (neg2 b135) (neg2 b105) (neg2 b73)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  exact u3x3 h.g9.c1262 (neg2 b195) (neg2 b57) b27

theorem d2776 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 201 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b170 : v 170 := u6x0 (d2766 v h) b201 (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b60 : ¬ v 60 := u5x0 (d2774 v h) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b173 : ¬ v 173 := u7x0 (d2775 v h) (neg2 b14) b201 b60 (neg2 b135) (neg2 b105) (neg2 b73)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b36 : ¬ v 36 := u4x2 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b42)
  have b142 : ¬ v 142 := u3x0 h.g6.c895 (neg2 b73) b36
  have b80 : ¬ v 80 := u3x1 h.g4.c473 (neg2 b61) b36
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b49 : v 49 := u3x2 h.g6.c854 (neg2 b137) (neg2 b74)
  have b43 : ¬ v 43 := u4x2 h.g2.c216 (neg2 b3) (neg2 b14) (neg2 b49)
  have b256 : ¬ v 256 := u3x0 h.g13.c1847 (neg2 b105) b43
  have b107 : ¬ v 107 := u3x0 h.g5.c667 (neg2 b74) b43
  have b81 : ¬ v 81 := u3x1 h.g4.c474 (neg2 b61) b43
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b96 : ¬ v 96 := u5x0 (d2748 v h) (neg2 b135) (neg2 b29) (neg2 b105) (neg2 b73)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : ¬ v 13 := u5x1 (d2175 v h) (neg2 b95) (neg2 b75) (neg2 b14) (neg2 b76)
  exact u3x3 h.g8.c1135 (neg2 b178) (neg2 b135) b13

theorem d2777 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b60 : ¬ v 60 := u5x0 (d2774 v h) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b14 : v 14 := u5x0 (d2760 v h) (neg2 b170) b187 (neg2 b135) b186
  have b201 : v 201 := u6x1 (d2776 v h) (neg2 b14) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b29 : ¬ v 29 := u4x2 h.g1.c174 (neg2 b3) (neg2 b14) (neg2 b35)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b95 : ¬ v 95 := u5x0 (d2175 v h) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b28 : ¬ v 28 := u4x1 h.g3.c330 (neg2 b24) (neg2 b31) (neg2 b35)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b58 : ¬ v 58 := u5x3 (d2176 v h) b28 b194 b197 (neg2 b135)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  exact u2x2 h.g12.c1763 (neg2 b247) b58

theorem d2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b60 : ¬ v 60 := u5x0 (d2774 v h) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b170 : ¬ v 170 := u5x0 (d2778 v h) (neg2 b3) (neg2 b135) (neg2 b105) (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b29 : ¬ v 29 := u5x2 (d2746 v h) b170 (neg2 b135) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b95 : ¬ v 95 := u4x1 (d2178 v h) (neg2 b75) (neg2 b76) (neg2 b138)
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 88 ∨ v 98 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : ¬ v 18 := u5x2 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b104) (neg2 b100)
  exact u3x3 h.g4.c598 (neg2 b100) (neg2 b84) b18

theorem d2781 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b29 : ¬ v 29 := u5x2 (d2746 v h) b170 (neg2 b135) (neg2 b105) (neg2 b73)
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b96 : ¬ v 96 := u4x0 (d2780 v h) (neg2 b88) b98 (neg2 b104)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b5 : ¬ v 5 := u4x1 h.g0.c86 (neg2 b1) (neg2 b36) (neg2 b38)
  have b17 : ¬ v 17 := u4x2 h.g1.c141 (neg2 b6) (neg2 b14) (neg2 b21)
  have b24 : ¬ v 24 := u4x2 h.g1.c162 (neg2 b6) (neg2 b14) (neg2 b28)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b31 : v 31 := u3x2 h.g12.c1767 (neg2 b247) (neg2 b54)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b31) (neg2 b37) (neg2 b38)
  exact u3x3 h.g12.c1766 (neg2 b247) (neg2 b53) b30

theorem d2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 29 ∨ ¬ v 34 ∨ ¬ v 88 ∨ ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b14 : v 14 := u6x0 (d2773 v h) (neg2 b170) (neg2 b60) (neg2 b76) (neg2 b135) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b12 : ¬ v 12 := u4x1 h.g1.c182 (neg2 b6) (neg2 b31) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b58 : ¬ v 58 := u3x1 h.g9.c1308 (neg2 b199) b35
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  have b43 : v 43 := u3x2 h.g13.c1847 (neg2 b256) (neg2 b105)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b13) (neg2 b43)
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b228 : ¬ v 228 := u3x0 h.g11.c1583 (neg2 b135) b49
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b30 : ¬ v 30 := u4x0 h.g3.c406 (neg2 b31) (neg2 b44) (neg2 b45)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b145 : ¬ v 145 := u3x1 h.g12.c1780 (neg2 b249) b30
  have b187 : ¬ v 187 := u3x0 h.g8.c1172 (neg2 b57) b12
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 31 ∨ v 29 ∨ ¬ v 47 ∨ ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b14 : v 14 := u6x0 (d2773 v h) (neg2 b170) (neg2 b60) (neg2 b76) (neg2 b135) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  have b150 : ¬ v 150 := u3x1 h.g12.c1781 (neg2 b249) b31
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b187 : v 187 := u7x0 (d2752 v h) (neg2 b91) b193 (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b10 : ¬ v 10 := u4x1 h.g2.c223 (neg2 b6) (neg2 b45) (neg2 b47)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : ¬ v 160 := u3x1 h.g10.c1403 (neg2 b209) b10
  exact u2x2 h.g9.c1316 (neg2 b201) b160

theorem d2784 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 91 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  exact u3x3 (d2167 v h) (neg2 b173) (neg2 b91) (neg2 b138)

theorem d2785 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 34 ∨ ¬ v 88 ∨ ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b58 : ¬ v 58 := u4x0 (d2784 v h) (neg2 b170) (neg2 b91) (neg2 b135)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b31 : ¬ v 31 := u8x0 (d2782 v h) b29 (neg2 b34) (neg2 b88) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  exact u8x8 (d2783 v h) (neg2 b249) b31 b29 (neg2 b47) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)

theorem d2786 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 29 ∨ ¬ v 1 ∨ v 129 ∨ v 119 ∨ ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 95 ∨ ¬ v 14 ∨ ¬ v 170 ∨ ¬ v 51 ∨ ¬ v 91 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b138 : ¬ v 138 := u3x2 (d2167 v h) (neg2 b173) (neg2 b91)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b17 : ¬ v 17 := u4x2 h.g1.c141 (neg2 b6) (neg2 b14) (neg2 b21)
  have b19 : ¬ v 19 := u4x1 h.g2.c303 (neg2 b16) (neg2 b44) (neg2 b47)
  have b5 : ¬ v 5 := u4x1 h.g0.c107 (neg2 b1) (neg2 b43) (neg2 b45)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b13) (neg2 b29)
  have b31 : ¬ v 31 := u4x1 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d2787 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 1 ∨ ¬ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  exact u4x4 h.g0.c90 (neg2 b1) (neg2 b13) (neg2 b36) (neg2 b42)

theorem d2788 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b58 : ¬ v 58 := u4x0 (d2784 v h) (neg2 b170) (neg2 b91) (neg2 b135)
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b14 : v 14 := u6x0 (d2773 v h) (neg2 b170) (neg2 b60) (neg2 b76) (neg2 b135) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b43 : v 43 := u3x2 h.g13.c1847 (neg2 b256) (neg2 b105)
  have b40 : ¬ v 40 := u4x1 h.g3.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b29 : ¬ v 29 := u14x1 (d2786 v h) (neg2 b173) (neg2 b1) b129 b119 (neg2 b43) (neg2 b47) (neg2 b95) (neg2 b14) (neg2 b170) (neg2 b51) (neg2 b91) (neg2 b135) (neg2 b73)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b34 : ¬ v 34 := u7x1 (d2785 v h) b29 (neg2 b88) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b49 : ¬ v 49 := u4x3 h.g2.c305 (neg2 b16) (neg2 b21) (neg2 b44)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b228 : ¬ v 228 := u3x0 h.g11.c1583 (neg2 b135) b49
  have b31 : v 31 := u8x1 (d2783 v h) (neg2 b249) b29 (neg2 b47) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 169 ∨ v 149 ∨ ¬ v 77 ∨ ¬ v 14 ∨ v 208 ∨ v 188 ∨ ¬ v 91 ∨ ¬ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b138 : ¬ v 138 := u3x2 (d2167 v h) (neg2 b173) (neg2 b91)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b49 : ¬ v 49 := u4x3 h.g2.c305 (neg2 b16) (neg2 b21) (neg2 b44)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b74 : ¬ v 74 := u3x1 h.g6.c854 (neg2 b137) b49
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  exact u3x3 h.g10.c1386 (neg2 b207) (neg2 b53) b4

theorem d2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b14 : v 14 := u6x0 (d2773 v h) (neg2 b170) (neg2 b60) (neg2 b76) (neg2 b135) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b88 : ¬ v 88 := u5x0 (d2788 v h) (neg2 b95) (neg2 b135) (neg2 b105) (neg2 b73)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b173 : ¬ v 173 := u10x0 (d2789 v h) b169 b149 (neg2 b77) (neg2 b14) b208 b188 (neg2 b91) (neg2 b135) (neg2 b73)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b49 : ¬ v 49 := u4x3 h.g3.c426 (neg2 b36) (neg2 b42) (neg2 b43)
  have b38 : ¬ v 38 := u4x2 h.g1.c204 (neg2 b6) (neg2 b14) (neg2 b42)
  have b137 : ¬ v 137 := u3x0 h.g6.c854 (neg2 b74) b49
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b138 : v 138 := u3x0 (d2464 v h) (neg2 b135) b137
  exact u2x2 h.g6.c855 (neg2 b138) b80

theorem d2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b104 : v 104 := u2x0 (d2711 v h) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b90 : ¬ v 90 := u4x0 (d2765 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b3 : ¬ v 3 := u4x0 (d2779 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b170 : v 170 := u4x0 (d2781 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b58 : ¬ v 58 := u4x0 (d2784 v h) (neg2 b170) (neg2 b91) (neg2 b135)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b95 : ¬ v 95 := u4x0 (d2790 v h) (neg2 b135) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b29 : ¬ v 29 := u5x2 (d2748 v h) (neg2 b96) (neg2 b135) (neg2 b105) (neg2 b73)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b160 : ¬ v 160 := u3x1 h.g12.c1783 (neg2 b249) b33
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b10 : v 10 := u3x2 h.g10.c1389 (neg2 b207) (neg2 b56)
  have b8 : v 8 := u3x2 h.g10.c1388 (neg2 b207) (neg2 b55)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2792 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 57 ∨ ¬ v 31 ∨ ¬ v 24 ∨ ¬ v 104 ∨ ¬ v 100 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2793 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 193 ∨ ¬ v 207 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b8 : ¬ v 8 := u4x0 h.g1.c186 (neg2 b14) (neg2 b32) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g1.c183 (neg2 b14) (neg2 b31) (neg2 b35)
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b54 : ¬ v 54 := u3x1 h.g10.c1387 (neg2 b207) b6
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b22) (neg2 b26)

theorem d2794 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 208 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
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
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b74 : ¬ v 74 := u2x1 h.g11.c1570 (neg2 b227)
  have b193 : ¬ v 193 := u9x0 (d2181 v h) b164 (neg2 b24) (neg2 b26) (neg2 b104) (neg2 b96) b198 (neg2 b76) b74
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b35 : ¬ v 35 := u10x0 (d2793 v h) b193 (neg2 b207) (neg2 b14) (neg2 b32) (neg2 b31) (neg2 b26) (neg2 b19) (neg2 b105) (neg2 b73)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26) (neg2 b27)

theorem d2795 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b1 : ¬ v 1 := u8x0 (d2794 v h) b208 (neg2 b76) (neg2 b96) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b3 : v 3 := u3x2 h.g5.c670 (neg2 b108) (neg2 b76)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b42 : v 42 := u3x2 h.g11.c1553 (neg2 b225) (neg2 b170)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b14 : ¬ v 14 := u4x1 h.g1.c195 (neg2 b3) (neg2 b36) (neg2 b42)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b209 : ¬ v 209 := u3x0 h.g10.c1404 (neg2 b170) b14
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d2796 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 96 ∨ ¬ v 60 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b1 : ¬ v 1 := u4x1 (d2787 v h) (neg2 b172) (neg2 b60) (neg2 b73)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  exact u4x4 (d2472 v h) b223 b225 (neg2 b80) b222

theorem d2797 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 53 ∨ ¬ v 31 ∨ ¬ v 24 ∨ ¬ v 104 ∨ ¬ v 100 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2798 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ v 209 ∨ v 199 ∨ v 179 ∨ v 189 ∨ v 225 ∨ ¬ v 96 ∨ ¬ v 51 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : ¬ v 201 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b29 : ¬ v 29 := u9x6 (d2500 v h) (neg2 b51) b189 b225 b209 b201 b197 b179 (neg2 b96)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u3x3 h.g9.c1310 (neg2 b200) (neg2 b105) b29

theorem d2799 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 187 ∨ ¬ v 208 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b120 : ¬ v 120 := u3x1 h.g10.c1395 (neg2 b208) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2800 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 96 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b172 : ¬ v 172 := u5x0 (d2796 v h) (neg2 b96) (neg2 b60) (neg2 b105) (neg2 b73)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b208 : v 208 := u7x0 (d2795 v h) (neg2 b76) (neg2 b96) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b3 : v 3 := u3x2 h.g10.c1392 (neg2 b208) (neg2 b105)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b225 : ¬ v 225 := u3x0 h.g11.c1553 (neg2 b170) b42
  have b80 : ¬ v 80 := u3x1 h.g7.c1089 (neg2 b173) b42
  have b37 : ¬ v 37 := u4x1 h.g3.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b4 : ¬ v 4 := u4x1 h.g1.c211 (neg2 b3) (neg2 b43) (neg2 b44)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b147 : ¬ v 147 := u3x0 h.g6.c926 (neg2 b73) b37
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b110 : ¬ v 110 := u3x1 h.g10.c1393 (neg2 b208) b4
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b179 : ¬ v 179 := u3x0 h.g8.c1142 (neg2 b170) b13
  have b199 : ¬ v 199 := u7x0 (d2797 v h) (neg2 b53) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b8 : v 8 := u4x0 (d2799 v h) (neg2 b187) (neg2 b208) (neg2 b73)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b35 : ¬ v 35 := u4x3 h.g1.c186 (neg2 b8) (neg2 b14) (neg2 b32)
  have b201 : v 201 := u10x0 (d2798 v h) b209 b199 b179 b189 b225 (neg2 b96) (neg2 b51) (neg2 b105) (neg2 b73)
  exact u3x3 h.g9.c1322 (neg2 b201) (neg2 b170) b35

theorem d2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b172 : ¬ v 172 := u5x0 (d2796 v h) (neg2 b96) (neg2 b60) (neg2 b105) (neg2 b73)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b91 : ¬ v 91 := u6x0 (d2800 v h) (neg2 b96) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b44 : ¬ v 44 := u4x3 h.g3.c421 (neg2 b36) (neg2 b37) (neg2 b43)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b74 : ¬ v 74 := u3x1 h.g4.c507 (neg2 b90) b44
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  exact u2x2 h.g7.c1043 (neg2 b167) b74

theorem d2802 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 42 ∨ ¬ v 165 ∨ ¬ v 51 ∨ v 256 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  exact u4x4 h.g0.c105 (neg2 b11) (neg2 b13) (neg2 b41) (neg2 b42)

theorem d2803 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 100 ∨ ¬ v 86 ∨ ¬ v 32 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36) (neg2 b39)

theorem d2804 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 109 ∨ ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b42 : v 42 := u3x2 h.g11.c1553 (neg2 b225) (neg2 b170)
  have b172 : ¬ v 172 := u6x0 (d2802 v h) (neg2 b42) (neg2 b165) (neg2 b51) b256 (neg2 b73)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b15 : ¬ v 15 := u4x0 h.g2.c279 (neg2 b21) (neg2 b36) (neg2 b42)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b37 : ¬ v 37 := u4x2 h.g2.c284 (neg2 b16) (neg2 b21) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g2.c305 (neg2 b16) (neg2 b21) (neg2 b44)
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b3 : ¬ v 3 := u4x0 h.g1.c195 (neg2 b14) (neg2 b36) (neg2 b42)
  have b145 : ¬ v 145 := u3x1 h.g11.c1549 (neg2 b225) b37
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b8 : ¬ v 8 := u4x1 h.g2.c222 (neg2 b6) (neg2 b45) (neg2 b46)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b26) (neg2 b43) (neg2 b47)
  exact u3x3 h.g9.c1265 (neg2 b196) (neg2 b105) b22

theorem d2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 49 ∨ ¬ v 44 ∨ ¬ v 81 ∨ ¬ v 1 ∨ v 113 ∨ ¬ v 85 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 51 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b169 : v 169 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b23 : ¬ v 23 := u4x0 h.g3.c366 (neg2 b26) (neg2 b44) (neg2 b47)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b2 : ¬ v 2 := u4x1 h.g0.c106 (neg2 b1) (neg2 b43) (neg2 b44)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b26) (neg2 b43) (neg2 b47)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  exact u8x8 (d2395 v h) b23 b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)

theorem d2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 49 ∨ ¬ v 44 ∨ ¬ v 81 ∨ ¬ v 1 ∨ v 113 ∨ ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 51 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b23 : ¬ v 23 := u4x0 h.g3.c366 (neg2 b26) (neg2 b44) (neg2 b47)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b26) (neg2 b46) (neg2 b47)
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b2 : ¬ v 2 := u4x1 h.g0.c106 (neg2 b1) (neg2 b43) (neg2 b44)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b26) (neg2 b43) (neg2 b47)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  exact u8x8 (d2395 v h) b23 b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)

theorem d2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 149 ∨ v 209 ∨ v 4 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 1 ∨ ¬ v 51 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b3 : ¬ v 3 := u4x0 h.g1.c212 (neg2 b6) (neg2 b43) (neg2 b45)
  have b2 : ¬ v 2 := u4x1 h.g0.c106 (neg2 b1) (neg2 b43) (neg2 b44)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2809 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ v 193 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 14 ∨ ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b109 : ¬ v 109 := u5x0 (d2803 v h) (neg2 b100) (neg2 b86) (neg2 b32) (neg2 b36)
  have b225 : ¬ v 225 := u8x0 (d2804 v h) b109 (neg2 b100) (neg2 b104) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b49 : ¬ v 49 := u4x3 h.g2.c225 (neg2 b6) (neg2 b14) (neg2 b45)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b169 : ¬ v 169 := u12x0 (d2805 v h) b49 (neg2 b44) (neg2 b81) (neg2 b1) b113 (neg2 b85) (neg2 b104) (neg2 b32) (neg2 b51) (neg2 b105) (neg2 b73)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b88 : ¬ v 88 := u11x0 (d2806 v h) b49 (neg2 b44) (neg2 b81) (neg2 b1) b113 (neg2 b100) (neg2 b104) (neg2 b51) (neg2 b105) (neg2 b73)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b43 : ¬ v 43 := u12x0 (d2808 v h) b149 b209 b4 (neg2 b44) (neg2 b45) (neg2 b6) (neg2 b76) (neg2 b1) (neg2 b51) (neg2 b105) (neg2 b73)
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b74 : ¬ v 74 := u3x1 h.g5.c667 (neg2 b107) b43
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b187 : v 187 := u9x0 (d2809 v h) b193 b189 (neg2 b21) (neg2 b14) (neg2 b91) (neg2 b95) (neg2 b105) (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b20 : ¬ v 20 := u4x2 h.g1.c147 (neg2 b12) (neg2 b14) (neg2 b21)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u3x3 h.g8.c1224 (neg2 b192) (neg2 b130) b20

theorem d2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 119 ∨ v 154 ∨ ¬ v 91 ∨ ¬ v 78 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b28 : ¬ v 28 := u4x3 h.g1.c162 (neg2 b6) (neg2 b14) (neg2 b24)
  have b173 : ¬ v 173 := u3x0 h.g7.c1087 (neg2 b78) b28
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b165 : ¬ v 165 := u6x2 (d2802 v h) (neg2 b172) (neg2 b42) (neg2 b51) b256 (neg2 b73)
  have b3 : ¬ v 3 := u4x0 h.g1.c195 (neg2 b14) (neg2 b36) (neg2 b42)
  have b38 : ¬ v 38 := u4x2 h.g1.c204 (neg2 b6) (neg2 b14) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  exact u2x2 h.g8.c1166 (neg2 b187) b53

theorem d2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u7x0 (d2810 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b108 : ¬ v 108 := u4x0 (d2661 v h) (neg2 b76) (neg2 b36) (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b14 : ¬ v 14 := u9x0 (d2811 v h) b119 b154 (neg2 b91) (neg2 b78) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b173 : ¬ v 173 := u3x0 h.g7.c1085 (neg2 b76) b14
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b1 : ¬ v 1 := u4x1 (d2787 v h) (neg2 b172) (neg2 b60) (neg2 b73)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b165 : ¬ v 165 := u6x2 (d2802 v h) (neg2 b172) (neg2 b42) (neg2 b51) b256 (neg2 b73)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b150 : ¬ v 150 := u3x1 h.g12.c1781 (neg2 b249) b31
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g10.c1424 (neg2 b211) (neg2 b54) b17

theorem d2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 110 ∨ ¬ v 37 ∨ ¬ v 36 ∨ ¬ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b30 : v 30 := u3x2 h.g9.c1311 (neg2 b200) (neg2 b110)
  exact u4x4 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36) (neg2 b37)

theorem d2814 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u7x0 (d2812 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u7x0 (d2810 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b189 : ¬ v 189 := u3x0 h.g8.c1187 (neg2 b170) b14
  have b172 : ¬ v 172 := u3x0 h.g7.c1078 (neg2 b69) b14
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g2.c270 (neg2 b18) (neg2 b21) (neg2 b32)
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b200 : ¬ v 200 := u5x0 (d2813 v h) (neg2 b110) (neg2 b37) (neg2 b36) (neg2 b105)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b58 : ¬ v 58 := u3x1 h.g9.c1308 (neg2 b199) b35
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b150 : ¬ v 150 := u3x1 h.g12.c1781 (neg2 b249) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b16 : v 16 := u3x2 h.g8.c1221 (neg2 b192) (neg2 b110)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b100 : ¬ v 100 := u7x0 (d2810 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b91 : ¬ v 91 := u7x0 (d2812 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b14 : v 14 := u7x0 (d2814 v h) (neg2 b104) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b225 : ¬ v 225 := u3x0 h.g11.c1553 (neg2 b170) b42
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b17 : ¬ v 17 := u4x0 h.g2.c246 (neg2 b21) (neg2 b24) (neg2 b28)
  have b15 : ¬ v 15 := u4x2 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g1.c162 (neg2 b14) (neg2 b24) (neg2 b28)
  have b22 : ¬ v 22 := u4x2 h.g1.c153 (neg2 b3) (neg2 b14) (neg2 b28)
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b88 : ¬ v 88 := u3x1 h.g5.c681 (neg2 b109) b43
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  exact u2x2 h.g10.c1435 (neg2 b213) b165

theorem d2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 18 ∨ ¬ v 79 ∨ ¬ v 32 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b35 : v 35 := u3x2 h.g7.c1088 (neg2 b173) (neg2 b79)
  exact u4x4 h.g2.c270 (neg2 b18) (neg2 b21) (neg2 b32) (neg2 b35)

theorem d2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b104 : ¬ v 104 := u6x0 (d2815 v h) (neg2 b32) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u5x0 (d2816 v h) (neg2 b18) (neg2 b79) (neg2 b32) (neg2 b77)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b14 : v 14 := u3x2 h.g7.c1078 (neg2 b172) (neg2 b69)
  exact u4x4 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36) (neg2 b42)

theorem d2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 109 ∨ v 128 ∨ v 123 ∨ v 217 ∨ v 247 ∨ ¬ v 43 ∨ ¬ v 74 ∨ v 32 ∨ v 102 ∨ ¬ v 36 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g3.c424 (neg2 b36) (neg2 b40) (neg2 b43)
  have b160 : ¬ v 160 := u3x1 h.g12.c1783 (neg2 b249) b33
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b127 : ¬ v 127 := u3x0 h.g5.c791 (neg2 b74) b47
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b55 : ¬ v 55 := u3x1 h.g9.c1306 (neg2 b199) b32
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b26 : ¬ v 26 := u4x1 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b40)
  have b46 : v 46 := u3x2 h.g5.c760 (neg2 b122) (neg2 b74)
  have b215 : ¬ v 215 := u3x0 h.g10.c1463 (neg2 b56) b26
  have b25 : ¬ v 25 := u4x1 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b46)
  have b216 : v 216 := u5x3 h.g10.c1442 (neg2 b78) b214 b215 b217
  exact u3x3 h.g10.c1469 (neg2 b216) (neg2 b120) b25

theorem d2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 32 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr z))
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b86 : ¬ v 86 := u3x1 h.g4.c599 (neg2 b100) b32
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  exact u2x2 h.g4.c635 (neg2 b104) b86

theorem d2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 32 ∨ ¬ v 60 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b1 : ¬ v 1 := u4x1 (d2787 v h) (neg2 b172) (neg2 b60) (neg2 b73)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b165 : ¬ v 165 := u6x2 (d2802 v h) (neg2 b172) (neg2 b42) (neg2 b51) b256 (neg2 b73)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b217 : ¬ v 217 := u2x0 h.g10.c1472 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  exact u13x13 (d2818 v h) (neg2 b99) (neg2 b109) b128 b123 b217 b247 (neg2 b43) (neg2 b74) b32 b102 (neg2 b36) (neg2 b105) (neg2 b73)

theorem d2821 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 217 ∨ v 25 ∨ ¬ v 78 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  exact u3x3 h.g10.c1462 (neg2 b215) (neg2 b55) b25

theorem d2822 (v : Nat → Prop) (h : Inputs v) : v 165 ∨ v 25 ∨ ¬ v 45 ∨ ¬ v 28 ∨ ¬ v 21 ∨ ¬ v 81 ∨ ¬ v 24 ∨ ¬ v 78 ∨ ¬ v 77 ∨ ¬ v 36 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : ¬ v 165 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u4x0 h.g2.c246 (neg2 b21) (neg2 b24) (neg2 b28)
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b49 : ¬ v 49 := u4x3 h.g3.c372 (neg2 b24) (neg2 b28) (neg2 b45)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b217 : ¬ v 217 := u2x0 h.g10.c1472 b165
  have b22 : v 22 := u6x0 (d2821 v h) b217 b25 (neg2 b78) (neg2 b105) (neg2 b73)
  have b43 : ¬ v 43 := u4x2 h.g3.c359 (neg2 b22) (neg2 b24) (neg2 b45)
  have b38 : ¬ v 38 := u4x3 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c237 (neg2 b21) (neg2 b22) (neg2 b28)
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b152 : ¬ v 152 := u3x0 h.g6.c957 (neg2 b73) b38
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b58 : ¬ v 58 := u3x1 h.g11.c1576 (neg2 b227) b49
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  exact u4x4 (d2467 v h) b152 b154 (neg2 b150) b153

theorem d2823 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 165 ∨ v 49 ∨ ¬ v 81 ∨ ¬ v 60 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b58 : ¬ v 58 := u3x1 h.g11.c1576 (neg2 b227) b49
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b255 : ¬ v 255 := u2x0 h.g12.c1838 b58
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  exact u4x4 (d2475 v h) (neg2 b88) b255 b256 b254

theorem d2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 34 ∨ v 108 ∨ ¬ v 86 ∨ ¬ v 60 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b1 : ¬ v 1 := u4x1 (d2513 v h) (neg2 b73) (neg2 b167) (neg2 b60)
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b34) (neg2 b36) (neg2 b41)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  exact u4x4 (d2458 v h) b109 b108 (neg2 b105) b107

theorem d2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b96 : ¬ v 96 := u5x0 (d2801 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b32 : ¬ v 32 := u5x0 (d2817 v h) (neg2 b60) (neg2 b170) (neg2 b105) (neg2 b73)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b172 : ¬ v 172 := u5x0 (d2820 v h) b32 (neg2 b60) (neg2 b105) (neg2 b73)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b25 : ¬ v 25 := u4x2 h.g2.c249 (neg2 b18) (neg2 b21) (neg2 b28)
  have b49 : ¬ v 49 := u4x3 h.g3.c372 (neg2 b24) (neg2 b28) (neg2 b45)
  have b165 : v 165 := u12x0 (d2822 v h) b25 (neg2 b45) (neg2 b28) (neg2 b21) (neg2 b81) (neg2 b24) (neg2 b78) (neg2 b77) (neg2 b36) (neg2 b105) (neg2 b73)
  have b43 : v 43 := u7x0 (d2823 v h) (neg2 b165) b49 (neg2 b81) (neg2 b60) (neg2 b105) (neg2 b73)
  have b22 : ¬ v 22 := u4x0 h.g3.c359 (neg2 b24) (neg2 b43) (neg2 b45)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b217 : v 217 := u6x1 (d2821 v h) b22 b25 (neg2 b78) (neg2 b105) (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b140 : ¬ v 140 := u3x1 h.g10.c1473 (neg2 b217) b22
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b167 : ¬ v 167 := u7x0 (d2824 v h) (neg2 b34) b108 (neg2 b86) (neg2 b60) (neg2 b105) (neg2 b73)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b26 : ¬ v 26 := u8x4 (d2355 v h) (neg2 b88) (neg2 b170) b256 (neg2 b95) (neg2 b24) (neg2 b104) b254
  have b40 : ¬ v 40 := u4x1 h.g3.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b160 : ¬ v 160 := u3x1 h.g11.c1477 (neg2 b217) b26
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  exact u4x4 h.g0.c68 (neg2 b1) (neg2 b11) (neg2 b29) (neg2 b34)

theorem d2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 74 ∨ v 149 ∨ ¬ v 22 ∨ ¬ v 23 ∨ v 60 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c43 (neg2 b2) (neg2 b22) (neg2 b23)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b4 : ¬ v 4 := u4x1 h.g1.c148 (neg2 b3) (neg2 b22) (neg2 b23)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b109 : ¬ v 109 := u5x0 (d2803 v h) (neg2 b100) (neg2 b86) (neg2 b32) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g3.c337 (neg2 b22) (neg2 b23) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b147 : ¬ v 147 := u3x0 h.g6.c926 (neg2 b73) b37
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b44 : ¬ v 44 := u4x3 h.g3.c358 (neg2 b22) (neg2 b23) (neg2 b43)
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  exact u3x3 h.g5.c698 (neg2 b112) (neg2 b74) b44

theorem d2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 22 ∨ v 88 ∨ ¬ v 165 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c148 (neg2 b3) (neg2 b22) (neg2 b23)
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c43 (neg2 b2) (neg2 b22) (neg2 b23)
  have b36 : ¬ v 36 := u8x0 (d2827 v h) (neg2 b74) b149 (neg2 b22) (neg2 b23) b60 (neg2 b105) (neg2 b73)
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b142 : ¬ v 142 := u3x0 h.g6.c895 (neg2 b73) b36
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b13 : v 13 := u3x2 h.g10.c1367 (neg2 b205) (neg2 b170)
  have b160 : ¬ v 160 := u3x1 h.g10.c1366 (neg2 b205) b9
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b28 : ¬ v 28 := u4x3 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b58 : ¬ v 58 := u3x1 h.g9.c1263 (neg2 b195) b28
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b12 : ¬ v 12 := u4x1 h.g1.c152 (neg2 b3) (neg2 b22) (neg2 b27)
  have b29 : ¬ v 29 := u4x2 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b34)
  have b30 : ¬ v 30 := u4x2 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b34)
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  have b44 : ¬ v 44 := u4x3 h.g3.c358 (neg2 b22) (neg2 b23) (neg2 b43)
  exact u3x3 h.g5.c698 (neg2 b112) (neg2 b74) b44

theorem d2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 4 ∨ v 28 ∨ ¬ v 13 ∨ v 23 ∨ v 207 ∨ ¬ v 165 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 76 ∨ ¬ v 85 ∨ ¬ v 170 ∨ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b196 : ¬ v 196 := u3x0 h.g9.c1266 (neg2 b110) b23
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  have b58 : ¬ v 58 := u3x1 h.g9.c1263 (neg2 b195) b28
  have b95 : ¬ v 95 := u5x0 (d2175 v h) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2831 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 28 ∨ ¬ v 178 ∨ ¬ v 13 ∨ v 23 ∨ v 207 ∨ ¬ v 165 ∨ v 187 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 76 ∨ ¬ v 85 ∨ ¬ v 170 ∨ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b110 : ¬ v 110 := u14x0 (d2830 v h) b4 b28 (neg2 b13) b23 b207 (neg2 b165) (neg2 b75) (neg2 b86) (neg2 b76) (neg2 b85) (neg2 b170) b135 (neg2 b73)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b14 : v 14 := u3x2 h.g8.c1187 (neg2 b189) (neg2 b170)
  have b209 : ¬ v 209 := u3x0 h.g10.c1400 (neg2 b145) b4
  have b11 : ¬ v 11 := u4x0 h.g0.c21 (neg2 b13) (neg2 b12) (neg2 b14)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : ¬ v 130 := u3x1 h.g8.c1134 (neg2 b178) b11
  exact u2x2 h.g10.c1391 (neg2 b208) b130

theorem d2832 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 108 ∨ ¬ v 22 ∨ v 60 ∨ ¬ v 105 ∨ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b107 : ¬ v 107 := u4x0 (d2523 v h) (neg2 b75) (neg2 b2) (neg2 b4)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  exact u3x3 h.g5.c680 (neg2 b109) (neg2 b86) b29

theorem d2833 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 23 ∨ ¬ v 22 ∨ v 57 ∨ ¬ v 165 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b140 : ¬ v 140 := u3x1 h.g10.c1362 (neg2 b205) b1
  have b13 : v 13 := u3x2 h.g10.c1367 (neg2 b205) (neg2 b170)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b4 : ¬ v 4 := u6x0 (d2832 v h) b108 (neg2 b22) b60 (neg2 b105) b94
  have b28 : v 28 := u15x1 (d2831 v h) b4 (neg2 b178) (neg2 b13) b23 b207 (neg2 b165) b187 (neg2 b75) (neg2 b86) (neg2 b76) (neg2 b85) (neg2 b170) b135 (neg2 b73)
  have b14 : ¬ v 14 := u4x1 h.g1.c153 (neg2 b3) (neg2 b22) (neg2 b28)
  have b209 : ¬ v 209 := u3x0 h.g10.c1404 (neg2 b170) b14
  have b189 : ¬ v 189 := u3x0 h.g8.c1187 (neg2 b170) b14
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : ¬ v 110 := u3x1 h.g10.c1393 (neg2 b208) b4
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2834 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 4 ∨ v 207 ∨ v 187 ∨ ¬ v 76 ∨ ¬ v 170 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b209 : ¬ v 209 := u3x0 h.g10.c1404 (neg2 b170) b14
  have b189 : ¬ v 189 := u3x0 h.g8.c1187 (neg2 b170) b14
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : ¬ v 110 := u3x1 h.g10.c1393 (neg2 b208) b4
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 88 ∨ ¬ v 165 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b23 : ¬ v 23 := u7x0 (d2829 v h) (neg2 b22) b88 (neg2 b165) (neg2 b170) (neg2 b105) (neg2 b73)
  have b1 : v 1 := u8x0 (d2833 v h) b23 (neg2 b22) b57 (neg2 b165) (neg2 b170) (neg2 b105) (neg2 b73)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b14 : v 14 := u7x0 (d2834 v h) b4 b207 b187 (neg2 b76) (neg2 b170) (neg2 b73)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b179 : ¬ v 179 := u3x0 h.g8.c1142 (neg2 b170) b13
  have b205 : ¬ v 205 := u3x0 h.g10.c1367 (neg2 b170) b13
  have b173 : ¬ v 173 := u3x0 h.g7.c1084 (neg2 b75) b13
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b11) (neg2 b22)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  exact u3x3 h.g12.c1747 (neg2 b245) (neg2 b165) b27

theorem d2836 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 14 ∨ ¬ v 167 ∨ ¬ v 165 ∨ v 187 ∨ ¬ v 75 ∨ ¬ v 170 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b205 : ¬ v 205 := u3x0 h.g10.c1367 (neg2 b170) b13
  have b173 : ¬ v 173 := u3x0 h.g7.c1084 (neg2 b75) b13
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b42 : v 42 := u3x2 h.g7.c1082 (neg2 b172) (neg2 b73)
  have b12 : ¬ v 12 := u4x0 h.g1.c210 (neg2 b14) (neg2 b41) (neg2 b42)
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b188 : ¬ v 188 := u3x0 h.g8.c1179 (neg2 b130) b12
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2837 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 195 ∨ ¬ v 165 ∨ ¬ v 100 ∨ v 135 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  exact u3x3 h.g11.c1710 (neg2 b241) (neg2 b165) b20

theorem d2838 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 165 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b22 : ¬ v 22 := u6x0 (d2835 v h) b88 (neg2 b165) (neg2 b170) (neg2 b105) (neg2 b73)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b96 : ¬ v 96 := u6x0 (d2837 v h) (neg2 b195) (neg2 b165) (neg2 b100) b135 (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b14 : v 14 := u7x0 (d2834 v h) b4 b207 b187 (neg2 b76) (neg2 b170) (neg2 b73)
  have b13 : v 13 := u8x0 (d2836 v h) (neg2 b14) (neg2 b167) (neg2 b165) b187 (neg2 b75) (neg2 b170) (neg2 b73)
  exact u5x5 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)

theorem d2839 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 75 ∨ ¬ v 104 ∨ ¬ v 91 ∨ ¬ v 170 ∨ v 256 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b96 : ¬ v 96 := u4x0 (d2780 v h) (neg2 b88) b98 (neg2 b104)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b13 : v 13 := u3x2 h.g7.c1084 (neg2 b173) (neg2 b75)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d2840 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 211 ∨ ¬ v 203 ∨ ¬ v 16 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : v 203 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g9.c1351 (neg2 b203) (neg2 b55)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16) (neg2 b18)

theorem d2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 95 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b88 : ¬ v 88 := u7x0 (d2839 v h) (neg2 b75) (neg2 b104) (neg2 b91) (neg2 b170) b256 (neg2 b73)
  have b165 : ¬ v 165 := u5x1 (d2838 v h) b88 (neg2 b170) (neg2 b105) (neg2 b73)
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b14 : ¬ v 14 := u5x3 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b76)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16)
  have b189 : ¬ v 189 := u3x0 h.g8.c1187 (neg2 b170) b14
  have b193 : ¬ v 193 := u3x0 h.g9.c1232 (neg2 b170) b21
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b212 : ¬ v 212 := u3x0 h.g10.c1431 (neg2 b115) b17
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b55 : ¬ v 55 := u5x0 (d2840 v h) (neg2 b211) (neg2 b203) (neg2 b16) (neg2 b2)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b23 : v 23 := u3x2 h.g9.c1266 (neg2 b196) (neg2 b110)
  exact u4x4 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d2842 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 245 ∨ ¬ v 178 ∨ ¬ v 16 ∨ v 191 ∨ ¬ v 6 ∨ v 60 ∨ ¬ v 105 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b7 : v 7 := u3x2 h.g8.c1132 (neg2 b178) (neg2 b120)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16)
  have b150 : ¬ v 150 := u3x1 h.g12.c1744 (neg2 b245) b24
  have b192 : ¬ v 192 := u3x0 h.g8.c1222 (neg2 b120) b18
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2843 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b88 : ¬ v 88 := u7x0 (d2839 v h) (neg2 b75) (neg2 b104) (neg2 b91) (neg2 b170) b256 (neg2 b73)
  have b165 : ¬ v 165 := u5x1 (d2838 v h) b88 (neg2 b170) (neg2 b105) (neg2 b73)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b13 : ¬ v 13 := u5x0 (d2841 v h) (neg2 b95) (neg2 b170) (neg2 b105) (neg2 b73)
  have b58 : ¬ v 58 := u3x1 h.g10.c1353 (neg2 b203) b13
  have b179 : ¬ v 179 := u3x0 h.g8.c1142 (neg2 b170) b13
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b196 : ¬ v 196 := u9x0 (d2842 v h) (neg2 b245) (neg2 b178) (neg2 b16) b191 (neg2 b6) b60 (neg2 b105) b190
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b7 : v 7 := u3x2 h.g9.c1351 (neg2 b203) (neg2 b55)
  have b211 : ¬ v 211 := u5x1 (d2840 v h) (neg2 b55) (neg2 b203) (neg2 b16) (neg2 b2)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b150 : ¬ v 150 := u3x1 h.g12.c1781 (neg2 b249) b31
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2845 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 7 ∨ v 23 ∨ v 4 ∨ v 25 ∨ v 134 ∨ v 209 ∨ v 169 ∨ v 187 ∨ ¬ v 75 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 244 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b203 : ¬ v 203 := u3x0 h.g9.c1351 (neg2 b55) b7
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b57 : ¬ v 57 := u6x0 (d2525 v h) b203 b134 b169 b202 (neg2 b75)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b145 : ¬ v 145 := u3x1 h.g12.c1743 (neg2 b245) b23
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b110 : ¬ v 110 := u3x1 h.g10.c1393 (neg2 b208) b4
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  exact u2x2 h.g8.c1174 (neg2 b188) b110

theorem d2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u7x0 (d2839 v h) (neg2 b75) (neg2 b104) (neg2 b91) (neg2 b170) b256 (neg2 b73)
  have b165 : ¬ v 165 := u5x1 (d2838 v h) b88 (neg2 b170) (neg2 b105) (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b95 : ¬ v 95 := u4x0 (d2843 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b4 : ¬ v 4 := u4x3 (d2523 v h) (neg2 b107) (neg2 b75) (neg2 b2)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b55 : ¬ v 55 := u14x0 (d2845 v h) b7 b23 b4 b25 b134 b209 b169 b187 (neg2 b75) (neg2 b76) (neg2 b85) b244 (neg2 b73)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b178 : ¬ v 178 := u3x0 h.g8.c1132 (neg2 b120) b7
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  exact u3x3 h.g9.c1317 (neg2 b201) (neg2 b140) b29

theorem d2847 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : ¬ v 195 := fun z => rejected (Or.inl z)
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b95 : ¬ v 95 := u4x0 (d2843 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b193 : ¬ v 193 := u4x2 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b196)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b58 : ¬ v 58 := u9x1 (d2601 v h) (neg2 b191) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b240 b238
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d2848 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b60 : ¬ v 60 := u4x0 (d2825 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b88 : ¬ v 88 := u7x0 (d2839 v h) (neg2 b75) (neg2 b104) (neg2 b91) (neg2 b170) b256 (neg2 b73)
  have b165 : ¬ v 165 := u5x1 (d2838 v h) b88 (neg2 b170) (neg2 b105) (neg2 b73)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b95 : ¬ v 95 := u4x0 (d2843 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b4 : ¬ v 4 := u4x3 (d2523 v h) (neg2 b107) (neg2 b75) (neg2 b2)
  have b16 : ¬ v 16 := u4x0 (d2846 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b195 : v 195 := u4x0 (d2847 v h) (neg2 b170) (neg2 b105) (neg2 b73)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b145 : ¬ v 145 := u3x1 h.g11.c1706 (neg2 b241) b16
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b6 : v 6 := u3x2 h.g10.c1387 (neg2 b207) (neg2 b54)
  have b8 : v 8 := u3x2 h.g10.c1388 (neg2 b207) (neg2 b55)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2849 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 77 ∨ v 211 ∨ v 199 ∨ v 19 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b125 : ¬ v 125 := u3x1 h.g8.c1223 (neg2 b192) b19
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b17 : v 17 := u3x2 h.g10.c1431 (neg2 b212) (neg2 b115)
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b20 : v 20 := u3x2 h.g8.c1224 (neg2 b192) (neg2 b130)
  exact u4x4 h.g0.c35 (neg2 b5) (neg2 b11) (neg2 b17) (neg2 b20)

theorem d2850 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 18 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b21 : ¬ v 21 := u4x1 h.g2.c249 (neg2 b18) (neg2 b25) (neg2 b28)
  have b19 : ¬ v 19 := u4x1 h.g2.c247 (neg2 b18) (neg2 b25) (neg2 b26)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b191 : ¬ v 191 := u3x0 h.g8.c1218 (neg2 b58) b21
  have b211 : ¬ v 211 := u3x0 h.g10.c1427 (neg2 b58) b21
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b192 : ¬ v 192 := u9x0 (d2849 v h) (neg2 b77) b211 b199 b19 (neg2 b32) (neg2 b18) (neg2 b105) (neg2 b73)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b160 : ¬ v 160 := u3x1 h.g9.c1230 (neg2 b193) b19
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b212 : ¬ v 212 := u3x0 h.g10.c1433 (neg2 b125) b19
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b169 : ¬ v 169 := u3x0 h.g7.c1064 (neg2 b86) b34
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d2851 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b100 : ¬ v 100 := u5x0 (d2850 v h) (neg2 b18) (neg2 b195) (neg2 b105) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b195)
  have b80 : ¬ v 80 := u6x2 (d2743 v h) (neg2 b78) (neg2 b95) b109 (neg2 b105) (neg2 b73)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b32 : v 32 := u3x2 h.g12.c1768 (neg2 b247) (neg2 b55)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 28 ∨ ¬ v 25 ∨ ¬ v 58 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g8.c1170 (neg2 b187) (neg2 b55)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  exact u4x4 h.g1.c165 (neg2 b8) (neg2 b14) (neg2 b25) (neg2 b28)

theorem d2853 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 115 ∨ ¬ v 28 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 58 ∨ ¬ v 32 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b14 : ¬ v 14 := u4x1 h.g1.c165 (neg2 b8) (neg2 b25) (neg2 b28)
  have b10 : ¬ v 10 := u4x1 h.g1.c163 (neg2 b8) (neg2 b25) (neg2 b26)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b207 : ¬ v 207 := u3x0 h.g10.c1390 (neg2 b58) b14
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : ¬ v 160 := u3x1 h.g10.c1403 (neg2 b209) b10
  exact u2x2 h.g9.c1316 (neg2 b201) b160

theorem d2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 209 ∨ ¬ v 213 ∨ ¬ v 3 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  exact u4x4 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 192 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b18 : ¬ v 18 := u4x0 (d2851 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b239 : ¬ v 239 := u3x0 h.g11.c1694 (neg2 b55) b18
  have b84 : ¬ v 84 := u5x0 h.g11.c1674 b238 b239 b240 b241
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b187 : ¬ v 187 := u5x0 (d2852 v h) (neg2 b28) (neg2 b25) (neg2 b58) (neg2 b55)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b212 : ¬ v 212 := u3x0 h.g10.c1431 (neg2 b115) b17
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b8 : ¬ v 8 := u11x0 (d2853 v h) b208 (neg2 b6) (neg2 b76) (neg2 b115) (neg2 b28) (neg2 b26) (neg2 b25) (neg2 b58) (neg2 b32) (neg2 b73)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b160 : ¬ v 160 := u5x0 (d2854 v h) (neg2 b209) (neg2 b213) (neg2 b3) (neg2 b15)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b30 : v 30 := u3x2 h.g9.c1311 (neg2 b200) (neg2 b110)
  exact u4x4 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b18 : ¬ v 18 := u4x0 (d2851 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b239 : ¬ v 239 := u3x0 h.g11.c1694 (neg2 b55) b18
  have b84 : ¬ v 84 := u5x0 h.g11.c1674 b238 b239 b240 b241
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b91 : ¬ v 91 := u5x0 (d2855 v h) (neg2 b192) (neg2 b195) (neg2 b105) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b6 : ¬ v 6 := u4x1 h.g1.c191 (neg2 b3) (neg2 b36) (neg2 b38)
  have b17 : ¬ v 17 := u4x1 h.g2.c275 (neg2 b15) (neg2 b36) (neg2 b38)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  exact u4x4 (d2460 v h) b119 b118 b117 (neg2 b115)

theorem d2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 193 ∨ v 187 ∨ ¬ v 77 ∨ v 114 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b145 : ¬ v 145 := u3x1 h.g9.c1228 (neg2 b193) b16
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 86 ∨ ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g7.c969 (neg2 b154) (neg2 b85)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  exact u4x4 h.g2.c327 (neg2 b24) (neg2 b25) (neg2 b31) (neg2 b32)

theorem d2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b18 : ¬ v 18 := u4x0 (d2851 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b239 : ¬ v 239 := u3x0 h.g11.c1694 (neg2 b55) b18
  have b84 : ¬ v 84 := u5x0 h.g11.c1674 b238 b239 b240 b241
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b154 : ¬ v 154 := u5x0 (d2858 v h) (neg2 b86) (neg2 b25) (neg2 b32) (neg2 b85)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b192 : ¬ v 192 := u4x0 (d2856 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b187 : ¬ v 187 := u5x0 (d2852 v h) (neg2 b28) (neg2 b25) (neg2 b58) (neg2 b55)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b90 : ¬ v 90 := u8x0 (d2857 v h) (neg2 b3) (neg2 b15) (neg2 b193) b187 (neg2 b77) b114 (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b213 : ¬ v 213 := u3x0 h.g10.c1438 (neg2 b150) b17
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b80 : ¬ v 80 := u3x1 h.g4.c473 (neg2 b61) b36
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b147 : ¬ v 147 := u5x2 (d2384 v h) (neg2 b73) (neg2 b2) (neg2 b5) (neg2 b152)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b12 : ¬ v 12 := u4x1 h.g2.c215 (neg2 b3) (neg2 b43) (neg2 b48)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  exact u3x3 h.g8.c1179 (neg2 b188) (neg2 b130) b12

theorem d2860 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b18 : ¬ v 18 := u4x0 (d2851 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b239 : ¬ v 239 := u3x0 h.g11.c1694 (neg2 b55) b18
  have b84 : ¬ v 84 := u5x0 h.g11.c1674 b238 b239 b240 b241
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b154 : ¬ v 154 := u5x0 (d2858 v h) (neg2 b86) (neg2 b25) (neg2 b32) (neg2 b85)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b192 : ¬ v 192 := u4x0 (d2856 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  exact u4x4 h.g0.c86 (neg2 b1) (neg2 b5) (neg2 b36) (neg2 b38)

theorem d2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b98 : ¬ v 98 := u2x0 h.g4.c581 (neg2 b55)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b18 : ¬ v 18 := u4x0 (d2851 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b239 : ¬ v 239 := u3x0 h.g11.c1694 (neg2 b55) b18
  have b84 : ¬ v 84 := u5x0 h.g11.c1674 b238 b239 b240 b241
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b192 : ¬ v 192 := u4x0 (d2856 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b154 : ¬ v 154 := u5x0 (d2858 v h) (neg2 b86) (neg2 b25) (neg2 b32) (neg2 b85)
  have b3 : v 3 := u4x0 (d2860 v h) (neg2 b195) (neg2 b105) (neg2 b73)
  have b15 : ¬ v 15 := u5x1 (d2859 v h) (neg2 b3) (neg2 b195) (neg2 b105) (neg2 b73)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  exact u3x3 h.g6.c957 (neg2 b152) (neg2 b73) b38

theorem d2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 15 ∨ ¬ v 152 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  exact u4x4 h.g0.c86 (neg2 b1) (neg2 b5) (neg2 b36) (neg2 b38)

theorem d2863 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 152 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u2x1 h.g6.c951 (neg2 b152)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b95 : ¬ v 95 := u5x0 (d2862 v h) b15 (neg2 b152) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : ¬ v 100 := u4x1 h.g13.c2100 (neg2 b96) (neg2 b193) (neg2 b196)
  exact u3x3 (d2456 v h) b100 b99 b98

theorem d2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 15 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b22) (neg2 b26)

theorem d2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 163 ∨ v 19 ∨ v 199 ∨ ¬ v 26 ∨ v 164 ∨ ¬ v 38 ∨ ¬ v 196 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b125 : ¬ v 125 := u3x1 h.g8.c1223 (neg2 b192) b19
  have b24 : v 24 := u3x2 h.g9.c1267 (neg2 b196) (neg2 b115)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 152 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b15 : v 15 := u4x0 (d2863 v h) (neg2 b152) (neg2 b105) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 (d2864 v h) (neg2 b15) (neg2 b22)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b54 : ¬ v 54 := u2x1 h.g6.c951 (neg2 b152)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b192 : ¬ v 192 := u9x0 (d2865 v h) b163 b19 b199 (neg2 b26) b164 (neg2 b38) (neg2 b196) (neg2 b73)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b160 : ¬ v 160 := u3x1 h.g9.c1230 (neg2 b193) b19
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b127 : v 127 := u4x0 (d2462 v h) b128 (neg2 b125) b129
  have b90 : ¬ v 90 := u8x0 (d2744 v h) (neg2 b38) (neg2 b77) b170 (neg2 b86) (neg2 b29) (neg2 b105) (neg2 b73)
  have b47 : v 47 := u3x2 h.g5.c791 (neg2 b127) (neg2 b74)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b43 : ¬ v 43 := u4x2 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b47)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b60 : ¬ v 60 := u3x0 h.g3.c467 (neg2 b74) b43
  have b107 : ¬ v 107 := u3x0 h.g5.c667 (neg2 b74) b43
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b80 : ¬ v 80 := u3x1 h.g4.c473 (neg2 b61) b36
  exact u2x2 h.g5.c668 (neg2 b108) b80

theorem d2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b15 : v 15 := u4x0 (d2863 v h) (neg2 b152) (neg2 b105) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 (d2864 v h) (neg2 b15) (neg2 b22)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d2866 v h) (neg2 b152) (neg2 b105) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : ¬ v 24 := u4x1 h.g3.c338 (neg2 b22) (neg2 b36) (neg2 b38)
  exact u3x3 h.g4.c551 (neg2 b95) (neg2 b78) b24

theorem d2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 153 ∨ ¬ v 22 ∨ v 109 ∨ ¬ v 105 ∨ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b96 : ¬ v 96 := u3x0 (d2864 v h) (neg2 b15) (neg2 b22)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b91 : ¬ v 91 := u3x1 (d2369 v h) (neg2 b153) (neg2 b95)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b17 : v 17 := u3x2 h.g6.c961 (neg2 b153) (neg2 b77)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b43 : ¬ v 43 := u4x2 h.g2.c296 (neg2 b15) (neg2 b17) (neg2 b45)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b108 : ¬ v 108 := u3x0 h.g5.c674 (neg2 b81) b43
  exact u4x4 (d2458 v h) b109 b108 (neg2 b105) b107

theorem d2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 15 ∨ ¬ v 153 ∨ v 109 ∨ ¬ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b91 : ¬ v 91 := u3x1 (d2369 v h) (neg2 b153) (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  exact u2x2 (d2333 v h) (neg2 b107) (neg2 b90)

theorem d2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b15 : ¬ v 15 := u6x0 (d2868 v h) (neg2 b153) (neg2 b22) b109 (neg2 b105) b94
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b95 : ¬ v 95 := u5x0 (d2869 v h) b15 (neg2 b153) b109 (neg2 b105)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b193 : ¬ v 193 := u4x2 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b196)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g11.c1693 (neg2 b239) (neg2 b54) b17

theorem d2871 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : ¬ v 104 := u3x2 (d2236 v h) (neg2 b96) (neg2 b154)
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 247 ∨ v 188 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 76 ∨ v 147 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x0 h.g1.c133 (neg2 b6) (neg2 b16) (neg2 b17)
  have b30 : ¬ v 30 := u4x2 h.g2.c259 (neg2 b16) (neg2 b17) (neg2 b31)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b53 : ¬ v 53 := u3x1 h.g12.c1766 (neg2 b247) b30
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2873 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 150 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b152 : ¬ v 152 := u3x0 (d2867 v h) (neg2 b105) (neg2 b73)
  have b153 : ¬ v 153 := u3x0 (d2870 v h) (neg2 b105) (neg2 b73)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2871 v h) (neg2 b154)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x0 (d2370 v h) (neg2 b154) (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b88 : v 88 := u2x1 h.g7.c965 (neg2 b154)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  have b17 : ¬ v 17 := u10x0 (d2872 v h) (neg2 b31) (neg2 b247) b188 (neg2 b86) (neg2 b6) (neg2 b16) (neg2 b76) b147 b186
  have b213 : ¬ v 213 := u3x0 h.g10.c1438 (neg2 b150) b17
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b99 : ¬ v 99 := u4x1 h.g13.c2091 (neg2 b95) (neg2 b193) (neg2 b196)
  have b85 : ¬ v 85 := u5x0 h.g11.c1711 b242 b243 b244 b245
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  exact u2x2 h.g4.c595 (neg2 b100) b85

theorem d2874 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 150 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b152 : ¬ v 152 := u3x0 (d2867 v h) (neg2 b105) (neg2 b73)
  have b153 : ¬ v 153 := u3x0 (d2870 v h) (neg2 b105) (neg2 b73)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2871 v h) (neg2 b154)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x0 (d2370 v h) (neg2 b154) (neg2 b95)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b15 : v 15 := u4x0 (d2873 v h) (neg2 b150) (neg2 b105) (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b88 : v 88 := u2x1 h.g7.c965 (neg2 b154)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

end Cached8101.FiveSquare
