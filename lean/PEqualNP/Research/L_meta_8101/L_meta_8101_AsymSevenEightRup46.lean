import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup45

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20205 (v : Nat → Prop) (h : Inputs v) : v 218 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 33 ∨ v 313 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : ¬ v 218 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b93 : ¬ v 93 := u17x0 (d20202 v h) b313 (neg2 b94) b217 b212 (neg2 b86) b20 (neg2 b17) (neg2 b508) (neg2 b2) (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b223 : v 223 := u8x0 (d19565 v h) b217 b8 b20 b222 (neg2 b17) b218 (neg2 b3)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b39 : v 39 := u12x0 (d20203 v h) b580 b35 b13 (neg2 b102) b33 (neg2 b94) b59 b27 b612 (neg2 b58) b444
  have b31 : ¬ v 31 := u4x1 h.g5.c446 (neg2 b30) (neg2 b38) (neg2 b39)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b323 : v 323 := u7x0 (d20204 v h) (neg2 b39) (neg2 b38) b13 b11 b59 (neg2 b58)
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b90 : v 90 := u5x0 (d18816 v h) (neg2 b323) b325 b328 b327
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b55 : v 55 := u5x1 (d18874 v h) (neg2 b90) (neg2 b311) b316 b313
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b54 : ¬ v 54 := u4x2 h.g6.c558 (neg2 b38) (neg2 b39) (neg2 b55)
  exact u2x2 h.g24.c2125 (neg2 b402) b54

theorem d20206 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 ∨ v 33 ∨ ¬ v 78 ∨ v 152 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b93 : ¬ v 93 := u17x0 (d20202 v h) b313 (neg2 b94) b217 b212 (neg2 b86) b20 (neg2 b17) (neg2 b508) (neg2 b2) (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b218 : v 218 := u15x0 (d20205 v h) (neg2 b101) (neg2 b102) b33 b313 b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b31 : v 31 := u17x7 (d18277 v h) (neg2 b17) (neg2 b24) b333 b361 b313 b608 b8 (neg2 b3) b26 (neg2 b78) (neg2 b86) b152 b20 (neg2 b101) (neg2 b58) (neg2 b18)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b39 : v 39 := u12x0 (d20203 v h) b580 b35 b13 (neg2 b102) b33 (neg2 b94) b59 b27 b612 (neg2 b58) b444
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d20207 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 217 ∨ v 222 ∨ v 20 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d20208 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 78 ∨ v 152 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b102 : ¬ v 102 := u15x1 (d20206 v h) (neg2 b101) b33 (neg2 b78) b152 b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b252 : v 252 := u8x1 (d20165 v h) b102 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b25 : ¬ v 25 := u4x2 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b30)
  exact u16x16 (d18581 v h) (neg2 b101) b33 (neg2 b88) b283 b331 b279 b327 b25 b325 b277 (neg2 b2) b333 b285 b26 b411 (neg2 b378)

theorem d20209 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 17 ∨ v 612 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b365 : ¬ v 365 := u5x0 (d18896 v h) b369 b24 b367 (neg2 b86)
  have b317 : ¬ v 317 := u5x0 (d18919 v h) b319 b321 b24 (neg2 b86)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d20210 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b93 : ¬ v 93 := u17x0 (d20202 v h) b313 (neg2 b94) b217 b212 (neg2 b86) b20 (neg2 b17) (neg2 b508) (neg2 b2) (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b33 : v 33 := u13x0 (d20208 v h) (neg2 b78) b152 b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b28 : ¬ v 28 := u3x0 (d18647 v h) (neg2 b30) (neg2 b38)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b16 : ¬ v 16 := u11x0 (d20209 v h) (neg2 b102) (neg2 b95) (neg2 b33) (neg2 b86) (neg2 b17) b612 (neg2 b3) (neg2 b58) (neg2 b5) (neg2 b6)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20211 (v : Nat → Prop) (h : Inputs v) : v 218 ∨ v 33 ∨ ¬ v 102 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : ¬ v 218 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b223 : v 223 := u8x0 (d19565 v h) b217 b8 b20 b222 (neg2 b17) b218 (neg2 b3)
  have b313 : v 313 := u15x4 (d20205 v h) b218 (neg2 b101) (neg2 b102) b33 b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : v 13 := u3x2 h.g18.c1577 (neg2 b313) (neg2 b58)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d20212 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 94 ∨ v 212 ∨ v 257 ∨ v 222 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b259 : v 259 := u14x3 (d18456 v h) (neg2 b3) (neg2 b14) b81 (neg2 b85) (neg2 b17) b20 b257 b222 (neg2 b94) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b34 : v 34 := u8x5 (d18329 v h) b16 b612 (neg2 b85) b4 b8 (neg2 b102) (neg2 b58)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  exact u4x4 (d18868 v h) b213 b7 b214 b212

theorem d20213 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u11x0 (d20201 v h) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b85 : v 85 := u11x0 (d20210 v h) b20 (neg2 b68) (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b14 : ¬ v 14 := u16x0 (d20212 v h) (neg2 b102) (neg2 b85) (neg2 b94) b212 b257 b222 b20 (neg2 b17) (neg2 b508) (neg2 b2) (neg2 b3) (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b33 : v 33 := u13x1 (d20211 v h) b218 (neg2 b102) b20 b59 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u11x11 (d20209 v h) (neg2 b16) (neg2 b102) (neg2 b95) (neg2 b33) (neg2 b86) (neg2 b17) b612 (neg2 b3) (neg2 b58) (neg2 b5) (neg2 b6)

theorem d20214 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 614 ∨ v 33 ∨ ¬ v 20 ∨ v 59 ∨ v 60 ∨ v 548 ∨ v 576 ∨ v 612 ∨ ¬ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b24 : ¬ v 24 := u8x0 (d17527 v h) (neg2 b2) (neg2 b18) (neg2 b52) b409 b59 (neg2 b382) (neg2 b20)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b93 : ¬ v 93 := u6x5 (d10205 v h) b24 (neg2 b317) b576 b578 b575
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : ¬ v 86 := u6x2 (d10149 v h) b24 (neg2 b317) b548 b547 b550
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d20215 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b20 : v 20 := u10x0 (d20213 v h) (neg2 b68) (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b102 : ¬ v 102 := u15x0 (d20214 v h) b614 b33 (neg2 b20) b59 b60 b548 b576 b612 (neg2 b2) (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b252 : v 252 := u8x1 (d20165 v h) b102 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b101 : v 101 := u7x4 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b7 b212
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b331 : v 331 := u6x0 (d18827 v h) (neg2 b88) b334 b333 (neg2 b329) b34
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  exact u3x3 h.g19.c1724 (neg2 b331) (neg2 b78) b4

theorem d20216 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : ¬ v 68 := u9x0 (d20215 v h) (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : v 59 := u11x2 (d20201 v h) (neg2 b173) b20 (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u16x16 (d19477 v h) (neg2 b138) b4 b34 b19 b575 (neg2 b378) b20 b571 (neg2 b17) b507 (neg2 b102) (neg2 b93) b35 b8 b21 (neg2 b3)

theorem d20217 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : ¬ v 68 := u9x0 (d20215 v h) (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b20 : v 20 := u9x0 (d20216 v h) (neg2 b17) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b614 : v 614 := u15x1 (d20214 v h) (neg2 b102) b33 (neg2 b20) b59 b60 b548 b576 b612 (neg2 b2) (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  exact u3x3 h.g39.c3454 (neg2 b614) (neg2 b329) b34

theorem d20218 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b17 : ¬ v 17 := u8x0 (d20217 v h) (neg2 b508) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : ¬ v 20 := u10x4 (d18384 v h) b17 b21 (neg2 b63) b19 (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b86 : ¬ v 86 := u7x2 (d18278 v h) b17 b19 b20 (neg2 b58) b443 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d20219 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 508 ∨ v 19 ∨ v 21 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u7x3 (d16378 v h) (neg2 b379) (neg2 b63) b19 b507 b21 b508
  have b86 : ¬ v 86 := u10x7 (d19782 v h) b576 b548 (neg2 b377) b19 b443 b444 b508 b21 b507
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d20222 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 33 ∨ v 17 ∨ v 508 ∨ v 21 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20223 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b508 : ¬ v 508 := u7x0 (d20218 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b63 : ¬ v 63 := u6x0 (d20219 v h) b508 b19 b21 (neg2 b58) b444
  have b17 : ¬ v 17 := u8x7 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b18) (neg2 b20) b444
  have b35 : v 35 := u8x0 (d20154 v h) b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b323 : ¬ v 323 := u6x0 (d20222 v h) b33 b17 b508 b21 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b347 : ¬ v 347 := u9x2 (d17335 v h) (neg2 b58) (neg2 b374) (neg2 b18) b21 (neg2 b2) (neg2 b20) (neg2 b378) b444
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d20224 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 142 ∨ v 576 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  exact u5x5 (d18938 v h) b2 b143 (neg2 b58) b144 b142

theorem d20225 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 69 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b142 : ¬ v 142 := u7x0 (d20092 v h) b60 b544 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b173 : ¬ v 173 := u9x0 (d20224 v h) b142 b576 (neg2 b508) b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  exact u14x14 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)

theorem d20226 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 35 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b142 : v 142 := u9x1 (d20224 v h) (neg2 b173) b576 (neg2 b508) b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b222 : v 222 := u10x3 (d18289 v h) b94 (neg2 b3) (neg2 b17) b253 b252 b217 b20 (neg2 b68) b10
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u2x2 h.g12.c1091 (neg2 b222) b22

theorem d20227 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 102 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 4 ∨ ¬ v 3 ∨ v 252 ∨ v 217 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 26 ∨ v 544 ∨ v 612 ∨ v 283 ∨ v 19 ∨ ¬ v 58 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b285 : v 285 := u15x1 (d20164 v h) (neg2 b102) b34 (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b95 : ¬ v 95 := u15x2 (d20166 v h) b34 (neg2 b102) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g15.c1368 (neg2 b285) b26
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  exact u10x10 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b252 b217 b20 (neg2 b68) b10

theorem d20228 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 584 ∨ v 33 ∨ v 7 ∨ v 20 ∨ v 59 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u3x3 (d18673 v h) (neg2 b50) (neg2 b52) (neg2 b34)

theorem d20229 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u8x0 (d20225 v h) b69 (neg2 b508) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b173 : ¬ v 173 := u12x0 (d20226 v h) b35 (neg2 b3) b20 (neg2 b17) (neg2 b508) b2 (neg2 b21) (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b31 : ¬ v 31 := u9x0 (d17681 v h) b212 b7 (neg2 b29) b222 b20 (neg2 b21) (neg2 b58) (neg2 b9)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b34 : ¬ v 34 := u10x0 (d20228 v h) b584 b33 b7 b20 b59 (neg2 b508) b2 (neg2 b58) (neg2 b9)
  have b102 : ¬ v 102 := u18x1 (d20227 v h) b34 (neg2 b137) (neg2 b172) b4 (neg2 b3) b252 b217 b20 (neg2 b68) (neg2 b17) b26 b544 b612 b283 b19 (neg2 b58) b10
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u14x14 (d18456 v h) (neg2 b3) (neg2 b14) b81 b259 (neg2 b85) (neg2 b17) b20 b257 b222 (neg2 b94) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)

theorem d20230 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 8 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b142 : v 142 := u9x1 (d20224 v h) (neg2 b173) b576 (neg2 b508) b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b222 : v 222 := u7x6 (d19059 v h) b8 b94 (neg2 b3) b217 b20 (neg2 b17)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  exact u4x4 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21) (neg2 b22)

theorem d20231 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u8x0 (d20225 v h) b69 (neg2 b508) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u8x0 (d20229 v h) (neg2 b17) (neg2 b508) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u12x0 (d20230 v h) b8 (neg2 b3) b20 (neg2 b17) (neg2 b508) b2 (neg2 b21) (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b101 : ¬ v 101 := u12x10 (d18565 v h) b2 b8 b4 (neg2 b3) (neg2 b85) b26 (neg2 b17) b411 (neg2 b58) b138 b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : v 222 := u7x2 (d20207 v h) b101 b217 b20 (neg2 b17) b8 (neg2 b3)
  exact u2x2 h.g12.c1090 (neg2 b222) (neg2 b86)

theorem d20232 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 26 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b101 : ¬ v 101 := u6x4 (d18182 v h) b2 b26 (neg2 b6) (neg2 b58) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d20233 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b17 : ¬ v 17 := u7x0 (d20231 v h) (neg2 b508) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : ¬ v 69 := u6x0 (d20232 v h) b26 b2 (neg2 b58) b444 (neg2 b6)
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b86 : ¬ v 86 := u7x2 (d18278 v h) b17 b19 b20 (neg2 b58) b443 b444
  have b173 : ¬ v 173 := u13x0 (d20170 v h) b20 b17 b576 (neg2 b29) b608 b81 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d20234 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ v 78 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 21 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ v 411 ∨ v 373 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  exact u8x8 (d19484 v h) (neg2 b7) b2 b142 b78 b159 b144 b34 b157

theorem d20235 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 102 ∨ v 7 ∨ v 20 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b173 : ¬ v 173 := u15x0 (d20234 v h) b20 b78 (neg2 b17) b508 (neg2 b21) b507 (neg2 b379) b443 b411 b373 b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b544 : v 544 := u14x0 (d20122 v h) b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b31 : ¬ v 31 := u9x0 (d17681 v h) b212 b7 (neg2 b29) b222 b20 (neg2 b21) (neg2 b58) (neg2 b9)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b323 : v 323 := u11x0 (d20096 v h) b2 b11 (neg2 b172) b138 b60 b548 b59 (neg2 b58) b444 (neg2 b18)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  exact u2x2 h.g12.c1092 (neg2 b223) b94

theorem d20236 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 279 ∨ v 327 ∨ v 25 ∨ ¬ v 87 ∨ ¬ v 102 ∨ v 1 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d20237 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 8 ∨ v 20 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b173 : ¬ v 173 := u15x0 (d20234 v h) b20 b78 (neg2 b17) b508 (neg2 b21) b507 (neg2 b379) b443 b411 b373 b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u11x0 (d20235 v h) (neg2 b102) b7 b20 b3 (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b33 : v 33 := u8x0 (d20236 v h) b279 b327 b25 (neg2 b87) (neg2 b102) b1 (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b95 : ¬ v 95 := u8x2 (d18419 v h) b39 b584 b35 b508 (neg2 b58) b443 b444
  have b81 : ¬ v 81 := u10x0 (d17958 v h) (neg2 b87) b352 b304 b37 b303 b351 b29 b508 b507
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  exact u8x8 (d19632 v h) b81 b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)

theorem d20238 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b173 : ¬ v 173 := u15x0 (d20234 v h) b20 b78 (neg2 b17) b508 (neg2 b21) b507 (neg2 b379) b443 b411 b373 b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b102 : ¬ v 102 := u10x0 (d20237 v h) (neg2 b8) b20 b3 (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b544 : v 544 := u14x0 (d20122 v h) b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b31 : ¬ v 31 := u9x0 (d17681 v h) b212 b7 (neg2 b29) b222 b20 (neg2 b21) (neg2 b58) (neg2 b9)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b323 : v 323 := u11x0 (d20096 v h) b2 b11 (neg2 b172) b138 b60 b548 b59 (neg2 b58) b444 (neg2 b18)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u6x6 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94) b580

theorem d20239 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b173 : ¬ v 173 := u15x0 (d20234 v h) b20 b78 (neg2 b17) b508 (neg2 b21) b507 (neg2 b379) b443 b411 b373 b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u9x0 (d20238 v h) b20 b3 (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b60 : v 60 := u14x5 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d20240 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ v 2 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  exact u10x10 (d20076 v h) b33 b2 (neg2 b21) (neg2 b68) (neg2 b58) b59 b373 (neg2 b20) (neg2 b18) b10

theorem d20241 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b20 : ¬ v 20 := u7x0 (d20240 v h) (neg2 b17) b2 (neg2 b21) (neg2 b58) (neg2 b18) b10
  have b3 : v 3 := u8x1 (d20239 v h) b20 (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b78 : v 78 := u15x2 (d20234 v h) (neg2 b173) b20 (neg2 b17) b508 (neg2 b21) b507 (neg2 b379) b443 b411 b373 b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b85 : ¬ v 85 := u10x3 (d18599 v h) b60 b4 (neg2 b3) b2 b508 b507 (neg2 b379) b373 b10
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d20242 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u6x0 (d20233 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b20 : ¬ v 20 := u7x0 (d20240 v h) (neg2 b17) b2 (neg2 b21) (neg2 b58) (neg2 b18) b10
  have b3 : v 3 := u8x1 (d20239 v h) b20 (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d20241 v h) (neg2 b17) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b60 : v 60 := u10x0 (d18599 v h) b4 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b87 : ¬ v 87 := u8x4 (d20236 v h) b33 b279 b327 b25 (neg2 b102) b1 (neg2 b58)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d20243 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 17 ∨ v 19 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b86 : ¬ v 86 := u7x2 (d18278 v h) b17 b19 b20 (neg2 b58) b443 b444
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u2x2 (d18831 v h) b172 b173

theorem d20244 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u6x0 (d20223 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b17 : ¬ v 17 := u6x0 (d20242 v h) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20243 v h) b17 b19 (neg2 b58) b444
  have b68 : ¬ v 68 := u8x2 (d18637 v h) (neg2 b21) b17 (neg2 b58) (neg2 b20) b444 (neg2 b18) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b26 : v 26 := u6x1 (d20232 v h) (neg2 b69) b2 (neg2 b58) b444 (neg2 b6)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  exact u3x3 (d19924 v h) b29 b208 b207

theorem d20245 (v : Nat → Prop) (h : Inputs v) : v 222 ∨ v 443 ∨ ¬ v 508 ∨ v 20 ∨ v 571 ∨ v 575 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 93 ∨ v 94 ∨ ¬ v 2 ∨ ¬ v 138 ∨ v 136 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : ¬ v 222 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b217 : v 217 := u7x3 (d19059 v h) b8 b94 (neg2 b3) b20 (neg2 b17) b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b7 : v 7 := u7x0 (d19083 v h) b94 (neg2 b18) b20 (neg2 b2) b212 b222
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b411 : v 411 := u16x11 (d19533 v h) b576 b35 b4 b19 b34 (neg2 b138) (neg2 b3) b8 b571 b575 b444 (neg2 b93) (neg2 b102) (neg2 b17) b612
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u10x10 (d18354 v h) (neg2 b88) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)

theorem d20246 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 508 ∨ v 20 ∨ v 571 ∨ v 575 ∨ ¬ v 102 ∨ v 8 ∨ v 94 ∨ ¬ v 2 ∨ ¬ v 138 ∨ ¬ v 173 ∨ v 136 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b222 : v 222 := u20x0 (d20245 v h) b443 (neg2 b508) b20 b571 b575 (neg2 b102) b8 (neg2 b93) b94 (neg2 b2) (neg2 b138) b136 (neg2 b3) (neg2 b17) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b7 : v 7 := u7x3 (d19850 v h) (neg2 b5) b217 b8 b94 b212 (neg2 b6)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b411 : v 411 := u16x11 (d19533 v h) b576 b35 b4 b19 b34 (neg2 b138) (neg2 b3) b8 b571 b575 b444 (neg2 b93) (neg2 b102) (neg2 b17) b612
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u15x15 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10

theorem d20247 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 39 ∨ ¬ v 508 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g5.c448 (neg2 b31) (neg2 b32) (neg2 b39) (neg2 b40)

theorem d20248 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 411 ∨ ¬ v 443 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  exact u4x4 (d12819 v h) (neg2 b411) (neg2 b382) (neg2 b24) (neg2 b17)

theorem d20249 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 31 ∨ v 20 ∨ v 575 ∨ ¬ v 376 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b443 : v 443 := u20x0 (d20246 v h) (neg2 b508) b20 b571 b575 (neg2 b102) b8 b94 (neg2 b2) (neg2 b138) (neg2 b173) b136 (neg2 b3) (neg2 b17) b21 b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b382 : ¬ v 382 := u4x0 (d20248 v h) (neg2 b411) (neg2 b443) (neg2 b17)
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b39 : ¬ v 39 := u4x1 (d20247 v h) (neg2 b66) (neg2 b508) (neg2 b31)
  exact u3x3 h.g29.c2558 (neg2 b508) (neg2 b65) b39

theorem d20250 (v : Nat → Prop) (h : Inputs v) : v 222 ∨ v 349 ∨ v 301 ∨ v 81 ∨ v 508 ∨ v 20 ∨ v 507 ∨ v 253 ∨ v 303 ∨ v 351 ∨ ¬ v 102 ∨ v 94 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : ¬ v 222 := fun z => rejected (Or.inl z)
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b217 : v 217 := u7x3 (d19059 v h) b8 b94 (neg2 b3) b20 (neg2 b17) b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b7 : v 7 := u7x0 (d19083 v h) b94 (neg2 b18) b20 (neg2 b2) b212 b222
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b347 : ¬ v 347 := u6x0 (d19915 v h) (neg2 b88) b37 b349 (neg2 b102) b351
  have b299 : ¬ v 299 := u6x0 (d19919 v h) (neg2 b88) b37 (neg2 b102) b303 b301
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20251 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b508 : ¬ v 508 := u15x0 (d20249 v h) (neg2 b31) b20 b575 (neg2 b376) b8 (neg2 b3) (neg2 b70) (neg2 b17) b21 b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b443 : v 443 := u9x5 (d13753 v h) b575 b21 b508 b576 b19 b444 b507 (neg2 b93)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b222 : v 222 := u18x0 (d20250 v h) b349 b301 b81 b508 b20 b507 b253 b303 b351 (neg2 b102) b94 (neg2 b2) (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b9)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b7 : v 7 := u7x3 (d19850 v h) (neg2 b5) b217 b8 b94 b212 (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d20252 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 612 ∨ ¬ v 87 ∨ v 568 ∨ v 373 ∨ v 34 ∨ v 26 ∨ v 572 ∨ v 4 ∨ v 1 ∨ ¬ v 70 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b375 : ¬ v 375 := u3x1 (d9444 v h) (neg2 b70) (neg2 b413)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b283 : v 283 := u6x3 (d18858 v h) (neg2 b281) (neg2 b87) b285 b26 b286
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b374 : v 374 := u4x1 (d10296 v h) (neg2 b82) b375 b373
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b570 : ¬ v 570 := u3x0 h.g34.c2998 (neg2 b365) b15
  exact u5x5 (d10480 v h) (neg2 b275) b1 b570 b568 (neg2 b91)

theorem d20253 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 413 ∨ v 612 ∨ v 576 ∨ ¬ v 87 ∨ v 34 ∨ v 60 ∨ v 27 ∨ ¬ v 101 ∨ v 572 ∨ ¬ v 102 ∨ v 291 ∨ v 339 ∨ ¬ v 93 ∨ v 19 ∨ v 4 ∨ ¬ v 138 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20254 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 576 ∨ ¬ v 87 ∨ v 568 ∨ v 373 ∨ v 34 ∨ v 26 ∨ v 27 ∨ v 572 ∨ v 291 ∨ v 339 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b413 : ¬ v 413 := u13x0 (d20252 v h) b612 (neg2 b87) b568 b373 b34 b26 b572 b4 b1 (neg2 b70) (neg2 b5) (neg2 b6)
  have b443 : v 443 := u20x0 (d20253 v h) b413 b612 b576 (neg2 b87) b34 b60 b27 (neg2 b101) b572 (neg2 b102) b291 b339 (neg2 b93) b19 b4 (neg2 b138) (neg2 b3) (neg2 b17) b444
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b382 : ¬ v 382 := u4x0 (d20248 v h) (neg2 b411) (neg2 b443) (neg2 b17)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b39 : ¬ v 39 := u4x1 (d20247 v h) (neg2 b66) (neg2 b508) (neg2 b31)
  exact u3x3 h.g29.c2558 (neg2 b508) (neg2 b65) b39

theorem d20255 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b20 : v 20 := u7x0 (d20251 v h) (neg2 b17) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b63 : v 63 := u7x0 (d19288 v h) b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b568 : ¬ v 568 := u2x0 (d18695 v h) b7
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b508 : ¬ v 508 := u18x0 (d20254 v h) b576 (neg2 b87) b568 b373 b34 b26 b27 b572 b291 b339 b4 (neg2 b3) (neg2 b70) (neg2 b17) b444 (neg2 b5) (neg2 b6)
  have b443 : v 443 := u9x5 (d13753 v h) b575 b21 b508 b576 b19 b444 b507 (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d20256 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 3 ∨ v 2 ∨ v 81 ∨ v 213 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b252 : v 252 := u6x0 (d19245 v h) (neg2 b138) (neg2 b9) b81 (neg2 b15) (neg2 b5)
  exact u2x2 h.g14.c1215 (neg2 b252) b12

theorem d20257 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 26 ∨ ¬ v 7 ∨ v 157 ∨ v 152 ∨ v 411 ∨ ¬ v 138 ∨ v 81 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b88 : ¬ v 88 := u17x5 (d18497 v h) b26 (neg2 b25) (neg2 b7) b157 b152 b333 b285 b411 (neg2 b101) (neg2 b29) b154 b144 b159 (neg2 b69) b4 (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20258 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 3 ∨ v 2 ∨ ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b7 : v 7 := u9x0 (d20256 v h) b3 b2 b81 b213 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b19 : ¬ v 19 := u14x0 (d20257 v h) b26 (neg2 b7) b157 b152 b411 (neg2 b138) b81 b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b413 : v 413 := u13x0 (d19476 v h) b35 (neg2 b69) (neg2 b7) b208 b19 b612 b2 b575 b444 b3 b539 b576
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b283 : v 283 := u6x5 (d18859 v h) (neg2 b281) b2 (neg2 b84) b285 b286
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  exact u8x8 (d17079 v h) b61 b21 (neg2 b29) (neg2 b25) b462 b450 (neg2 b379) b17

theorem d20259 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 26 ∨ v 3 ∨ v 2 ∨ ¬ v 508 ∨ v 20 ∨ v 17 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b7 : v 7 := u9x0 (d20256 v h) b3 b2 b81 b213 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b275 : ¬ v 275 := u6x0 (d20093 v h) (neg2 b92) b4 b60 b572 b3
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b413 : v 413 := u14x0 (d13714 v h) b1 b4 b3 b2 b572 b35 b444 b612 b539 (neg2 b102) (neg2 b5) (neg2 b6) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b329 : ¬ v 329 := u3x1 h.g34.c3034 (neg2 b574) b4
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b540 : ¬ v 540 := u7x0 (d11512 v h) b386 b1 b414 b2 b411 (neg2 b376)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b614 : ¬ v 614 := u4x1 (d18803 v h) (neg2 b542) (neg2 b7) (neg2 b359)
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d20260 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 2 ∨ ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b7 : v 7 := u9x0 (d20256 v h) b3 b2 b81 b213 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b26 : v 26 := u10x0 (d20258 v h) b3 b2 (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u11x0 (d20259 v h) (neg2 b26) b3 b2 (neg2 b508) b20 b17 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b413 : v 413 := u13x0 (d19476 v h) b35 (neg2 b69) (neg2 b7) b208 b19 b612 b2 b575 b444 b3 b539 b576
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  exact u6x6 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b15) (neg2 b5)

theorem d20261 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 26 ∨ v 333 ∨ v 285 ∨ ¬ v 92 ∨ v 2 ∨ v 20 ∨ v 218 ∨ v 213 ∨ v 144 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 223 ∨ v 142 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b78 : v 78 := u5x1 (d18937 v h) b2 b143 b142 b144
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d20262 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 4 ∨ v 411 ∨ v 26 ∨ v 333 ∨ v 2 ∨ ¬ v 101 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d19475 v h) b331 b2 b26 b411 (neg2 b69) b283 (neg2 b101) b333 b285

theorem d20263 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 85 ∨ v 14 ∨ v 4 ∨ v 543 ∨ v 571 ∨ ¬ v 92 ∨ v 544 ∨ v 572 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b311 : ¬ v 311 := u6x1 (d10137 v h) b14 b546 b544 b543 (neg2 b85)
  exact u5x5 (d10191 v h) b311 b574 b572 b571 (neg2 b92)

theorem d20264 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 2 ∨ ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : ¬ v 19 := u17x0 (d20261 v h) b26 b333 b285 (neg2 b92) b2 b20 b218 b213 b144 (neg2 b101) (neg2 b29) b223 b142 (neg2 b18) (neg2 b6) (neg2 b9)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b571 : ¬ v 571 := u2x0 h.g34.c3003 (neg2 b79)
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b78 : ¬ v 78 := u8x0 (d20262 v h) b4 b411 b26 b333 b2 (neg2 b101) (neg2 b69)
  have b143 : v 143 := u5x2 (d18937 v h) b2 b78 b142 b144
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b39 : ¬ v 39 := u3x2 (d18679 v h) (neg2 b7) (neg2 b13)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b12 : ¬ v 12 := u4x1 (d10553 v h) (neg2 b25) (neg2 b59) (neg2 b152)
  have b23 : v 23 := u8x1 (d18036 v h) b39 (neg2 b79) b14 (neg2 b102) (neg2 b93) (neg2 b85) b575
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b329 : ¬ v 329 := u9x0 (d20263 v h) (neg2 b85) b14 b4 b543 b571 (neg2 b92) b544 b572
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  exact u4x4 h.g4.c390 (neg2 b22) (neg2 b23) (neg2 b46) (neg2 b47)

theorem d20266 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 85 ∨ v 411 ∨ v 34 ∨ v 4 ∨ v 540 ∨ ¬ v 33 ∨ ¬ v 7 ∨ ¬ v 59 ∨ ¬ v 92 ∨ v 2 ∨ v 544 ∨ v 572 ∨ v 612 ∨ v 144 ∨ ¬ v 102 ∨ v 60 ∨ ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b143 : v 143 := u5x2 (d18937 v h) b2 b78 b142 b144
  have b157 : v 157 := u8x7 (d19484 v h) (neg2 b7) b2 b142 b78 b159 b144 b34
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b12 : ¬ v 12 := u4x2 (d10551 v h) (neg2 b33) (neg2 b157) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b413 : ¬ v 413 := u14x0 (d11790 v h) b612 b544 b12 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)
  have b329 : ¬ v 329 := u9x0 (d20263 v h) (neg2 b85) b14 b4 b543 b571 (neg2 b92) b544 b572
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d20267 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 411 ∨ v 34 ∨ v 4 ∨ v 540 ∨ ¬ v 33 ∨ ¬ v 7 ∨ ¬ v 59 ∨ v 333 ∨ v 285 ∨ ¬ v 92 ∨ v 2 ∨ v 544 ∨ v 572 ∨ v 612 ∨ v 144 ∨ ¬ v 102 ∨ v 60 ∨ ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b78 : v 78 := u20x0 (d20266 v h) (neg2 b85) b411 b34 b4 b540 (neg2 b33) (neg2 b7) (neg2 b59) (neg2 b92) b2 b544 b572 b612 b144 (neg2 b102) b60 (neg2 b84) (neg2 b5) (neg2 b6)
  have b414 : v 414 := u6x0 (d19048 v h) (neg2 b85) b4 (neg2 b78) b285 b286
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u6x6 (d18824 v h) b2 (neg2 b329) (neg2 b84) b333 b334 b331

theorem d20268 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 333 ∨ v 285 ∨ ¬ v 92 ∨ v 2 ∨ v 544 ∨ v 572 ∨ ¬ v 508 ∨ v 576 ∨ v 27 ∨ v 189 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 86 ∨ v 60 ∨ ¬ v 84 ∨ v 17 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b85 : ¬ v 85 := u21x0 (d20267 v h) b411 b34 b4 b540 (neg2 b33) (neg2 b7) (neg2 b59) b333 b285 (neg2 b92) b2 b544 b572 b612 b144 (neg2 b102) b60 (neg2 b84) (neg2 b5) (neg2 b6)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b78 : v 78 := u8x3 (d19484 v h) (neg2 b7) b2 b142 b159 b144 b34 b157
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b281 : ¬ v 281 := u6x0 (d18859 v h) b2 (neg2 b84) b285 b286 b283
  have b329 : ¬ v 329 := u6x1 (d18824 v h) b2 (neg2 b84) b333 b334 b331
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d20269 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 411 ∨ v 35 ∨ v 8 ∨ ¬ v 7 ∨ ¬ v 25 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 26 ∨ v 253 ∨ v 333 ∨ v 285 ∨ v 2 ∨ v 81 ∨ v 20 ∨ v 218 ∨ v 213 ∨ v 27 ∨ v 189 ∨ v 144 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 86 ∨ v 60 ∨ ¬ v 84 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b85 : ¬ v 85 := u2x1 h.g12.c1076 (neg2 b217)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b78 : v 78 := u8x3 (d19484 v h) (neg2 b7) b2 b142 b159 b144 b34 b157
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d20088 v h) b34 (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411

theorem d20270 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 35 ∨ ¬ v 19 ∨ v 253 ∨ v 291 ∨ v 339 ∨ v 81 ∨ v 20 ∨ v 27 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 443 ∨ v 21 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20271 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 26 ∨ v 291 ∨ v 339 ∨ v 2 ∨ v 81 ∨ v 20 ∨ v 86 ∨ ¬ v 69 ∨ v 443 ∨ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b88 : v 88 := u16x0 (d20270 v h) b35 (neg2 b19) b253 b291 b339 b81 b20 b27 (neg2 b101) (neg2 b93) b443 b21 b444 (neg2 b6) b10
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b411 : v 411 := u29x1 (d20269 v h) (neg2 b33) b35 b8 (neg2 b7) (neg2 b25) b4 (neg2 b19) (neg2 b26) b253 b333 b285 b2 b81 b20 b218 b213 b27 b189 b144 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) b86 b60 (neg2 b84) (neg2 b6) (neg2 b9)
  exact u2x2 h.g24.c2161 (neg2 b411) (neg2 b79)

theorem d20272 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b3 : v 3 := u9x0 (d20260 v h) b2 (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u9x0 (d20264 v h) b2 (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : v 19 := u23x0 (d20268 v h) (neg2 b26) (neg2 b3) b333 b285 (neg2 b92) b2 b544 b572 (neg2 b508) b576 b27 b189 b144 (neg2 b102) (neg2 b93) b86 b60 (neg2 b84) b17 b444 (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b7 : ¬ v 7 := u17x0 (d20271 v h) b4 (neg2 b19) (neg2 b26) b291 b339 b2 b81 b20 b86 (neg2 b69) b443 b21 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b252 : v 252 := u6x0 (d19245 v h) (neg2 b138) (neg2 b9) b81 (neg2 b15) (neg2 b5)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d20273 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 85 ∨ ¬ v 25 ∨ ¬ v 33 ∨ v 34 ∨ v 543 ∨ v 26 ∨ v 4 ∨ v 544 ∨ v 608 ∨ v 612 ∨ v 607 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u10x10 (d19933 v h) (neg2 b305) b610 b208 b207 (neg2 b33) b614 b608 b612 (neg2 b25) b607

theorem d20274 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 79 ∨ ¬ v 7 ∨ v 8 ∨ v 60 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d20275 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ v 35 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 92 ∨ v 8 ∨ v 26 ∨ v 4 ∨ v 572 ∨ v 608 ∨ v 612 ∨ v 27 ∨ v 189 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 86 ∨ v 60 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d20276 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 35 ∨ v 8 ∨ v 410 ∨ v 375 ∨ v 409 ∨ v 374 ∨ ¬ v 508 ∨ v 27 ∨ v 189 ∨ v 194 ∨ v 192 ∨ v 187 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b66 : ¬ v 66 := u4x0 (d20247 v h) (neg2 b39) (neg2 b508) (neg2 b31)
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  exact u2x2 h.g37.c3247 b382 b66

theorem d20277 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 138 ∨ ¬ v 3 ∨ v 410 ∨ v 375 ∨ v 409 ∨ v 374 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 508 ∨ v 27 ∨ v 189 ∨ ¬ v 101 ∨ v 86 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b25 : v 25 := u16x0 (d20276 v h) b35 b8 b410 b375 b409 b374 (neg2 b508) b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  have b33 : ¬ v 33 := u19x1 (d20275 v h) (neg2 b25) b35 b34 (neg2 b7) (neg2 b92) b8 b26 b4 b572 b608 b612 b27 b189 (neg2 b101) (neg2 b102) b86 b60 (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b15 : ¬ v 15 := u6x4 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b5)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  exact u2x2 (d18686 v h) (neg2 b66) b32

theorem d20278 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ v 375 ∨ v 374 ∨ v 339 ∨ v 291 ∨ v 94 ∨ v 27 ∨ ¬ v 101 ∨ v 443 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20279 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u8x0 (d20272 v h) (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : v 7 := u13x0 (d20278 v h) b8 b375 b374 b339 b291 b94 b27 (neg2 b101) b443 b444 (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b138 : ¬ v 138 := u18x1 (d20277 v h) (neg2 b7) (neg2 b3) b410 b375 b409 b374 b26 (neg2 b2) (neg2 b508) b27 b189 (neg2 b101) b86 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b25 : v 25 := u16x0 (d20276 v h) b35 b8 b410 b375 b409 b374 (neg2 b508) b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b59 : v 59 := u5x0 (d9726 v h) (neg2 b382) b409 b410 b15
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b329 : ¬ v 329 := u14x0 (d20273 v h) (neg2 b85) (neg2 b25) (neg2 b33) b34 b543 b26 b4 b544 b608 b612 b607 b208 b207
  exact u6x6 (d20274 v h) b329 (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)

theorem d20280 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 138 ∨ v 157 ∨ v 152 ∨ v 411 ∨ v 410 ∨ v 375 ∨ v 409 ∨ v 374 ∨ ¬ v 2 ∨ ¬ v 508 ∨ v 189 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 86 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b25 : v 25 := u16x0 (d20276 v h) b35 b8 b410 b375 b409 b374 (neg2 b508) b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  have b33 : ¬ v 33 := u19x1 (d20275 v h) (neg2 b25) b35 b34 (neg2 b7) (neg2 b92) b8 b26 b4 b572 b608 b612 b27 b189 (neg2 b101) (neg2 b102) b86 b60 (neg2 b9)
  have b88 : ¬ v 88 := u17x5 (d18497 v h) b26 (neg2 b25) (neg2 b7) b157 b152 b333 b285 b411 (neg2 b101) (neg2 b29) b154 b144 b159 (neg2 b69) b4 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b15 : ¬ v 15 := u6x4 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b5)
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 (d20247 v h) (neg2 b66) (neg2 b39) (neg2 b508) (neg2 b31)

theorem d20281 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b2 : v 2 := u8x0 (d20272 v h) (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b3 : ¬ v 3 := u8x0 (d20279 v h) (neg2 b508) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b7 : ¬ v 7 := u19x0 (d20280 v h) (neg2 b138) b157 b152 b411 b410 b375 b409 b374 (neg2 b2) (neg2 b508) b189 (neg2 b101) (neg2 b29) b86 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b222 : v 222 := u7x6 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b212
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20282 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 26 ∨ v 291 ∨ v 339 ∨ v 4 ∨ v 2 ∨ ¬ v 19 ∨ v 20 ∨ v 86 ∨ ¬ v 69 ∨ v 443 ∨ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b81 : v 81 := u17x7 (d20271 v h) (neg2 b7) b4 (neg2 b19) (neg2 b26) b291 b339 b2 b20 b86 (neg2 b69) b443 b21 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20283 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u7x0 (d20281 v h) b20 b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b26 : v 26 := u17x1 (d20261 v h) (neg2 b19) b333 b285 (neg2 b92) b2 b20 b218 b213 b144 (neg2 b101) (neg2 b29) b223 b142 (neg2 b18) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u16x0 (d20282 v h) (neg2 b26) b291 b339 b4 b2 (neg2 b19) b20 b86 (neg2 b69) b443 b21 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b78 : ¬ v 78 := u5x1 (d18947 v h) b252 b10 b253 b254
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : v 143 := u5x2 (d18937 v h) b2 b78 b142 b144
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d20284 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 26 ∨ v 576 ∨ ¬ v 508 ∨ v 2 ∨ v 34 ∨ ¬ v 20 ∨ v 189 ∨ ¬ v 69 ∨ v 17 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b25 : v 25 := u16x0 (d20276 v h) b35 b8 b410 b375 b409 b374 (neg2 b508) b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  exact u10x10 (d19933 v h) (neg2 b305) b610 b208 b207 (neg2 b33) b614 b608 b612 (neg2 b25) b607

theorem d20285 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 576 ∨ ¬ v 508 ∨ ¬ v 138 ∨ ¬ v 20 ∨ v 17 ∨ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b252 : v 252 := u6x0 (d19245 v h) (neg2 b138) (neg2 b9) b81 (neg2 b15) (neg2 b5)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d20286 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 2 ∨ v 34 ∨ ¬ v 20 ∨ v 17 ∨ v 21 ∨ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b7 : v 7 := u11x0 (d20285 v h) b576 (neg2 b508) (neg2 b138) (neg2 b20) b17 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b26 : v 26 := u14x1 (d20284 v h) (neg2 b7) b576 (neg2 b508) b2 b34 (neg2 b20) b189 (neg2 b69) b17 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b3 : ¬ v 3 := u23x2 (d20268 v h) b19 (neg2 b26) b333 b285 (neg2 b92) b2 b544 b572 (neg2 b508) b576 b27 b189 b144 (neg2 b102) (neg2 b93) b86 b60 (neg2 b84) b17 b444 (neg2 b5) (neg2 b6)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b413 : v 413 := u13x0 (d19476 v h) b35 (neg2 b69) (neg2 b7) b208 b19 b612 b2 b575 b444 b3 b539 b576
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b25 : v 25 := u16x0 (d20276 v h) b35 b8 b410 b375 b409 b374 (neg2 b508) b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  exact u3x3 h.g39.c3454 (neg2 b614) (neg2 b329) b34

theorem d20287 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 508 ∨ v 2 ∨ ¬ v 20 ∨ ¬ v 69 ∨ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b1 : ¬ v 1 := u3x0 (d18715 v h) (neg2 b7) (neg2 b33)
  exact u7x7 (d14106 v h) b1 b2 b540 b59 b411 b539 (neg2 b69)

theorem d20288 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 34 ∨ ¬ v 20 ∨ v 17 ∨ v 21 ∨ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b508 : ¬ v 508 := u11x0 (d20286 v h) b2 b34 (neg2 b20) b17 b21 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u10x0 (d20287 v h) b508 b2 (neg2 b20) (neg2 b69) b17 b21 b444 (neg2 b5) (neg2 b9)
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b37 : v 37 := u10x1 (d14382 v h) b612 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d20289 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 259 ∨ v 7 ∨ v 34 ∨ ¬ v 20 ∨ v 17 ∨ v 21 ∨ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b138 : ¬ v 138 := u11x3 (d20285 v h) b7 b576 (neg2 b508) (neg2 b20) b17 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  exact u3x3 h.g8.c764 (neg2 b137) (neg2 b88) b34

theorem d20290 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : ¬ v 17 := u6x0 (d20255 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b20 : v 20 := u6x0 (d20283 v h) b21 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b2 : v 2 := u10x0 (d20288 v h) b34 (neg2 b20) b17 b21 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b24 : ¬ v 24 := u6x0 (d19450 v h) (neg2 b2) b212 (neg2 b20) b213 (neg2 b18)
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b508 : ¬ v 508 := u12x0 (d20289 v h) b259 b7 b34 (neg2 b20) b17 b21 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d20291 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 508 ∨ v 213 ∨ v 26 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 86 ∨ v 17 ∨ v 60 ∨ ¬ v 84 ∨ v 2 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b317 : ¬ v 317 := u6x1 (d10134 v h) b15 b542 b540 b539 (neg2 b84)
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d20292 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 26 ∨ v 2 ∨ ¬ v 21 ∨ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b20 : v 20 := u18x0 (d20291 v h) (neg2 b508) b213 b26 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) b86 b17 b60 (neg2 b84) b2 (neg2 b21) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b25 : v 25 := u8x1 (d20038 v h) (neg2 b21) (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b576 : v 576 := u11x1 (d20285 v h) b7 (neg2 b508) (neg2 b138) (neg2 b20) b17 b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u9x1 (d20256 v h) b7 b2 b81 b213 (neg2 b69) (neg2 b5) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u8x8 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86 b79

theorem d20293 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 540 ∨ v 8 ∨ ¬ v 7 ∨ v 20 ∨ v 213 ∨ v 26 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 84 ∨ v 2 ∨ ¬ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b317 : ¬ v 317 := u6x1 (d10134 v h) b15 b542 b540 b539 (neg2 b84)
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d20294 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 40 ∨ v 113 ∨ v 17 ∨ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  exact u5x5 (d18880 v h) b112 b114 b113 b58 b17

theorem d20295 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u5x0 (d20290 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b508 : ¬ v 508 := u9x0 (d20292 v h) b26 b2 (neg2 b21) b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b79 : ¬ v 79 := u16x0 (d20293 v h) b540 b8 (neg2 b7) b20 b213 b26 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) b60 (neg2 b84) b2 (neg2 b21) (neg2 b9)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b33 : ¬ v 33 := u8x3 (d19103 v h) (neg2 b25) b35 b189 b194 b27 b86 b79
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b40 : v 40 := u8x1 (d14230 v h) (neg2 b59) (neg2 b377) b444 b443 (neg2 b102) b35 b33
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b78 : v 78 := u5x1 (d18937 v h) b2 b143 b142 b144
  have b34 : ¬ v 34 := u7x0 (d20294 v h) (neg2 b38) (neg2 b40) b113 b17 b58 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b411 : v 411 := u10x7 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b507 b60
  exact u2x2 h.g24.c2160 (neg2 b411) (neg2 b78)

theorem d20296 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b58 : ¬ v 58 := u5x0 (d20244 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b21 : v 21 := u5x0 (d20290 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b508 : ¬ v 508 := u9x0 (d20292 v h) b26 b2 (neg2 b21) b58 b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20295 v h) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b25 : v 25 := u8x1 (d20038 v h) (neg2 b21) (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b3 : v 3 := u7x1 (d13696 v h) b11 b2 b540 b373 b539 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b379 : ¬ v 379 := u10x1 (d14012 v h) (neg2 b102) b508 b612 b34 b37 b10 b411 b507 b60
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  exact u2x2 h.g29.c2530 b379 (neg2 b79)

theorem d20297 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 2 ∨ v 411 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  exact u4x4 (d13658 v h) (neg2 b444) (neg2 b138) b411 b60

theorem d20298 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 612 ∨ v 37 ∨ v 8 ∨ ¬ v 58 ∨ v 2 ∨ v 508 ∨ ¬ v 379 ∨ v 34 ∨ ¬ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b60 : v 60 := u10x9 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b414 : v 414 := u4x0 (d18830 v h) b413 b411 b8
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b138 : ¬ v 138 := u3x2 (d10453 v h) (neg2 b444) (neg2 b414)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u4x4 (d15548 v h) b2 b137 (neg2 b58) b138

theorem d20299 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u4x0 (d20296 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b102 : ¬ v 102 := u12x0 (d20298 v h) b612 b37 b8 (neg2 b58) b2 b508 (neg2 b379) b34 (neg2 b444) (neg2 b6) b10
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  exact u3x3 h.g12.c1038 (neg2 b207) (neg2 b85) b8

theorem d20300 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 2 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b444 : v 444 := u4x0 (d20296 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b69 : ¬ v 69 := u4x0 (d20297 v h) b2 b411 (neg2 b444)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b7 : ¬ v 7 := u6x0 (d20299 v h) (neg2 b58) b2 (neg2 b18) (neg2 b6) (neg2 b9)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d20301 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u4x0 (d20296 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u4x0 (d20297 v h) b2 b411 (neg2 b444)
  have b17 : v 17 := u5x0 (d20300 v h) b2 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : v 21 := u8x4 (d19938 v h) b548 b576 (neg2 b20) b63 (neg2 b17) (neg2 b68) (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u10x10 (d20076 v h) b33 b2 (neg2 b21) (neg2 b68) (neg2 b58) b59 b373 (neg2 b20) (neg2 b18) b10

theorem d20302 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b8 : v 8 := u8x3 (d18522 v h) (neg2 b69) b138 b60 (neg2 b444) b4 (neg2 b18) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b3 : ¬ v 3 := u5x4 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d20303 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u4x0 (d20296 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b2 : v 2 := u4x0 (d20301 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u7x0 (d20302 v h) b4 (neg2 b2) (neg2 b444) (neg2 b5) (neg2 b18) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b323 : v 323 := u11x0 (d20069 v h) b7 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b61) b19 (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d20305 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 544 ∨ v 310 ∨ v 358 ∨ v 12 ∨ v 149 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 543 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : ¬ v 78 := u9x7 (d19679 v h) b12 (neg2 b85) b543 b544 b358 b310 b22 (neg2 b93)
  exact u5x5 (d18848 v h) b147 b78 b148 b149 b18

theorem d20306 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b22 : v 22 := u10x0 (d20305 v h) b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b20 : v 20 := u5x0 (d20243 v h) b17 b19 (neg2 b58) b444
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b3 : v 3 := u6x3 (d15831 v h) b17 (neg2 b58) b18 b444 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b25 : ¬ v 25 := u8x0 (d19103 v h) b35 b189 (neg2 b33) b194 b27 b86 b79
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d20307 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 60 ∨ v 8 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 576 ∨ v 608 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  exact u6x6 (d17660 v h) (neg2 b578) b23 b17 b444 (neg2 b58) b443

theorem d20308 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 612 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 576 ∨ v 608 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b3 : v 3 := u6x3 (d15831 v h) b17 (neg2 b58) b18 b444 b60
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b16 : v 16 := u12x0 (d20307 v h) b60 b8 (neg2 b27) (neg2 b19) b576 b608 b17 b2 b444 b18 (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d20309 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 576 ∨ v 608 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b60 : v 60 := u12x0 (d20308 v h) b612 (neg2 b35) (neg2 b27) (neg2 b19) b576 b608 b17 b2 b444 b18 (neg2 b6)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d20310 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 7 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b39 : ¬ v 39 := u3x2 (d18679 v h) (neg2 b7) (neg2 b13)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b508 : ¬ v 508 := u11x0 (d20309 v h) (neg2 b35) (neg2 b27) (neg2 b19) b576 b608 b17 b2 b444 b18 (neg2 b6)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b26 : ¬ v 26 := u11x1 (d18596 v h) (neg2 b35) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  exact u8x8 (d18422 v h) b3 b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)

theorem d20311 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b20 : v 20 := u7x0 (d20310 v h) (neg2 b7) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b39 : ¬ v 39 := u3x2 (d18679 v h) (neg2 b7) (neg2 b13)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  exact u3x3 (d18713 v h) (neg2 b35) (neg2 b20) (neg2 b19)

theorem d20312 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b7 : ¬ v 7 := u6x0 (d20311 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b35 : ¬ v 35 := u11x1 (d20309 v h) (neg2 b508) (neg2 b27) (neg2 b19) b576 b608 b17 b2 b444 b18 (neg2 b6)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b88 : v 88 := u11x1 (d18589 v h) b95 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b33 : v 33 := u10x2 (d20228 v h) (neg2 b34) b584 b7 b20 b59 (neg2 b508) b2 (neg2 b58) (neg2 b9)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b317 : ¬ v 317 := u6x1 (d10205 v h) b24 b576 b578 b575 (neg2 b93)
  have b454 : v 454 := u8x4 (d15801 v h) b61 b17 (neg2 b34) b450 (neg2 b376) (neg2 b33) b18
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b335 : v 335 := u2x1 h.g26.c2342 (neg2 b454)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d20313 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 37 ∨ v 95 ∨ ¬ v 33 ∨ v 508 ∨ ¬ v 27 ∨ v 5 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b3 : v 3 := u6x3 (d15831 v h) b17 (neg2 b58) b18 b444 b60
  have b4 : v 4 := u10x1 (d18599 v h) b60 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b81 : v 81 := u11x4 (d18589 v h) b95 b88 b252 (neg2 b29) (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  exact u2x2 h.g39.c3436 (neg2 b612) (neg2 b81)

theorem d20314 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 20 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b508 : ¬ v 508 := u7x0 (d20312 v h) b20 b17 b2 b444 (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b60 : v 60 := u13x0 (d20313 v h) b37 b95 (neg2 b33) b508 (neg2 b27) b5 b17 b2 b444 b18 (neg2 b6) b10
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b3 : ¬ v 3 := u3x2 (d18658 v h) (neg2 b8) (neg2 b33)
  have b14 : ¬ v 14 := u3x1 (d18678 v h) (neg2 b39) (neg2 b8)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  exact u6x6 (d10137 v h) b14 (neg2 b311) b546 b544 b543 (neg2 b85)

theorem d20315 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b508 : ¬ v 508 := u7x0 (d20312 v h) b20 b17 b2 b444 (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : v 35 := u7x0 (d20314 v h) b20 b17 b2 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b26 : ¬ v 26 := u11x1 (d18596 v h) (neg2 b35) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  exact u8x8 (d18422 v h) b3 b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)

theorem d20316 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 16 ∨ v 544 ∨ v 5 ∨ ¬ v 101 ∨ v 243 ∨ ¬ v 29 ∨ v 2 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b21 : v 21 := u3x1 (d18796 v h) (neg2 b100) b243
  have b12 : ¬ v 12 := u4x2 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b16)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u10x10 (d20305 v h) b22 b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18

theorem d20317 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 7 ∨ v 5 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b13 : v 13 := u10x0 (d20316 v h) (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b275 : v 275 := u12x0 (d13155 v h) (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444
  exact u5x5 (d10482 v h) (neg2 b275) b17 b576 b578 (neg2 b93)

theorem d20318 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u6x0 (d20315 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u6x0 (d20311 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b35 : v 35 := u10x0 (d20317 v h) (neg2 b508) (neg2 b20) b7 b5 b17 b2 b444 b18 (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b576 : v 576 := u9x4 (d19224 v h) b19 b411 b8 b444 (neg2 b93) b18 b443 b575
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b429 : ¬ v 429 := u8x0 (d17314 v h) b443 b18 (neg2 b21) b8 (neg2 b20) (neg2 b378) b444
  have b430 : ¬ v 430 := u8x0 (d17324 v h) b443 b18 (neg2 b21) b8 (neg2 b20) (neg2 b378) b444
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d20319 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 578 ∨ ¬ v 20 ∨ v 7 ∨ v 5 ∨ v 17 ∨ ¬ v 93 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b275 : v 275 := u12x0 (d13155 v h) (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444
  exact u5x5 (d10482 v h) (neg2 b275) b17 b576 b578 (neg2 b93)

theorem d20320 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 508 ∨ ¬ v 20 ∨ v 7 ∨ v 5 ∨ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b576 : v 576 := u11x0 (d20319 v h) b578 (neg2 b20) b7 b5 b17 (neg2 b93) (neg2 b377) b59 (neg2 b378) b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b3 : v 3 := u6x3 (d15831 v h) b17 (neg2 b58) b18 b444 b60
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : ¬ v 16 := u10x1 (d20316 v h) b13 b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d20321 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b5 : ¬ v 5 := u6x0 (d20306 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u6x0 (d20311 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d20315 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20318 v h) b17 b2 b444 (neg2 b6) (neg2 b9)
  have b39 : ¬ v 39 := u10x0 (d20320 v h) b508 (neg2 b20) b7 b5 b17 b2 b444 b18 (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b576 : v 576 := u9x4 (d19224 v h) b19 b411 b8 b444 (neg2 b93) b18 b443 b575
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b21 : v 21 := u13x0 (d20035 v h) b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 b5 (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20322 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ v 576 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b19 : v 19 := u9x0 (d19224 v h) b411 b8 b444 b576 (neg2 b93) b18 b443 b575
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d20323 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ v 576 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b142 : v 142 := u9x1 (d20224 v h) (neg2 b173) b576 (neg2 b508) b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b22 : v 22 := u10x0 (d20305 v h) b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d20324 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 7 ∨ v 213 ∨ ¬ v 5 ∨ v 576 ∨ v 144 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 58 ∨ v 69 ∨ v 2 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b143 : v 143 := u5x2 (d18214 v h) b2 b142 b144 b69
  have b214 : v 214 := u5x3 (d18869 v h) b213 b7 (neg2 b58) b212
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b608 : v 608 := u10x5 (d20091 v h) (neg2 b13) (neg2 b101) (neg2 b93) b576 (neg2 b29) (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  exact u2x2 (d18686 v h) (neg2 b66) b32

theorem d20325 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 576 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b7 : ¬ v 7 := u7x0 (d20322 v h) (neg2 b5) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u7x0 (d20323 v h) (neg2 b5) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b11 : v 11 := u14x0 (d20324 v h) b7 b213 (neg2 b5) b576 b144 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) b69 b2 b444 (neg2 b9)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b22 : v 22 := u10x0 (d20305 v h) b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d20326 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 63 ∨ v 576 ∨ v 2 ∨ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d20327 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  exact u3x3 h.g24.c2187 (neg2 b413) (neg2 b305) b12

theorem d20328 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 7 ∨ v 20 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : ¬ v 5 := u6x0 (d20325 v h) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u3x2 (d18679 v h) (neg2 b7) (neg2 b13)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b508 : ¬ v 508 := u6x0 (d20327 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : v 21 := u13x0 (d20035 v h) b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 b5 (neg2 b9)
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b79 : ¬ v 79 := u8x3 (d17991 v h) b23 b364 b316 b14 (neg2 b93) (neg2 b85) b575
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d20329 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ v 193 ∨ v 352 ∨ v 304 ∨ v 508 ∨ v 5 ∨ ¬ v 17 ∨ v 194 ∨ ¬ v 93 ∨ v 192 ∨ ¬ v 85 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b79 : v 79 := u5x4 (d18904 v h) b193 b35 b194 b192
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  exact u10x10 (d18396 v h) (neg2 b93) b349 b301 b352 b304 b21 (neg2 b85) b508 b507 b10

theorem d20330 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u6x0 (d20327 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : ¬ v 5 := u6x0 (d20325 v h) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b39 : ¬ v 39 := u3x2 (d18679 v h) (neg2 b7) (neg2 b13)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b19 : v 19 := u7x0 (d20328 v h) (neg2 b7) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b21 : v 21 := u16x0 (d20329 v h) (neg2 b19) b193 b352 b304 b508 b5 (neg2 b17) b194 (neg2 b93) b192 (neg2 b85) (neg2 b58) b444 b443 b10
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d20331 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u6x0 (d20327 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : ¬ v 5 := u6x0 (d20325 v h) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b21 : v 21 := u13x0 (d20035 v h) b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 b5 (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b27 : v 27 := u16x10 (d18526 v h) (neg2 b173) (neg2 b58) b337 b289 (neg2 b379) b443 (neg2 b378) b179 (neg2 b101) (neg2 b29) b20 b444 b19 b5 (neg2 b9)
  have b544 : ¬ v 544 := u6x1 (d19389 v h) (neg2 b21) b148 (neg2 b29) b149 b18
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b81 : v 81 := u11x4 (d18589 v h) b95 b88 b252 (neg2 b29) (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b3 : ¬ v 3 := u3x2 (d18658 v h) (neg2 b8) (neg2 b33)
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b16 : ¬ v 16 := u3x0 (d18728 v h) (neg2 b8) (neg2 b40)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  exact u6x6 (d10138 v h) (neg2 b317) b16 b546 b544 b543 (neg2 b85)

theorem d20332 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 7 ∨ ¬ v 13 ∨ v 20 ∨ ¬ v 173 ∨ v 187 ∨ ¬ v 85 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b79 : v 79 := u5x2 (d18903 v h) b189 b187 b27 b188
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b212 : ¬ v 212 := u9x0 (d18008 v h) (neg2 b79) (neg2 b13) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b9)
  have b214 : v 214 := u5x3 (d18869 v h) b213 b7 (neg2 b58) b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b24 : ¬ v 24 := u12x1 (d18229 v h) (neg2 b15) (neg2 b13) (neg2 b93) b27 b576 (neg2 b101) (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  exact u6x6 (d18547 v h) b24 b32 (neg2 b79) (neg2 b93) (neg2 b102) b20

theorem d20333 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : ¬ v 5 := u6x0 (d20325 v h) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b508 : ¬ v 508 := u6x0 (d20327 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u6x0 (d20330 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u6x0 (d20331 v h) b20 b2 b444 (neg2 b6) (neg2 b9)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b27 : v 27 := u11x0 (d20332 v h) b7 (neg2 b13) b20 (neg2 b173) b187 (neg2 b85) (neg2 b58) b444 b443 (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b26 : v 26 := u5x0 (d18841 v h) b78 b154 b152 b153
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b305 : ¬ v 305 := u6x1 (d10267 v h) b30 b610 b608 (neg2 b101) b607
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d20334 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20333 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b576 : v 576 := u6x1 (d20325 v h) (neg2 b5) b2 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b508 : v 508 := u7x1 (d15182 v h) b2 (neg2 b379) b60 b10 b33 b373
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  exact u10x10 (d20305 v h) b22 b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18

theorem d20335 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 576 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b374 : ¬ v 374 := u8x1 (d17316 v h) b3 (neg2 b58) b18 b8 (neg2 b20) (neg2 b378) b444
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u5x5 (d10272 v h) b38 (neg2 b305) b614 b612 (neg2 b102)

theorem d20336 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 576 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b5 : ¬ v 5 := u5x0 (d20334 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20333 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d20335 v h) b576 (neg2 b20) (neg2 b17) b2 b444 b18 (neg2 b6) b10
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : v 60 := u7x3 (d15182 v h) b2 b508 (neg2 b379) b10 b33 b373
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b27 : ¬ v 27 := u10x1 (d15222 v h) (neg2 b26) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33 b59
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b87 : ¬ v 87 := u9x0 (d19763 v h) b339 (neg2 b58) b5 b443 b27 (neg2 b101) b444 b291
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b214 : v 214 := u5x3 (d18869 v h) b213 b7 (neg2 b58) b212
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u5x5 (d10349 v h) b24 (neg2 b365) b445 b443 b444

theorem d20337 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u5x0 (d20334 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20333 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d20335 v h) b576 (neg2 b20) (neg2 b17) b2 b444 b18 (neg2 b6) b10
  have b19 : v 19 := u6x0 (d20336 v h) b576 b2 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b374 : ¬ v 374 := u8x1 (d17316 v h) b3 (neg2 b58) b18 b8 (neg2 b20) (neg2 b378) b444
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d20338 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b17 : v 17 := u5x0 (d20321 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20333 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b5 : ¬ v 5 := u5x0 (d20334 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b576 : v 576 := u5x0 (d20337 v h) b2 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b508 : v 508 := u7x1 (d15182 v h) b2 (neg2 b379) b60 b10 b33 b373
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b16 : ¬ v 16 := u10x1 (d20316 v h) b13 b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : ¬ v 35 := u4x2 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b39)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20339 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 20 ∨ ¬ v 69 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b346 : ¬ v 346 := u4x0 (d19218 v h) b208 b207 (neg2 b69)
  have b298 : ¬ v 298 := u4x0 (d19217 v h) b208 b207 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b33 : v 33 := u5x1 (d19580 v h) b4 b10 b18 (neg2 b69)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b7 : v 7 := u12x1 (d19843 v h) (neg2 b84) b8 b94 (neg2 b6) b297 b345 b217 b298 b346 b475 (neg2 b5)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b63 : v 63 := u8x4 (d19582 v h) b4 (neg2 b85) b8 b544 b10 b60 b507
  have b19 : ¬ v 19 := u8x1 (d20129 v h) b87 b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b25 : ¬ v 25 := u8x0 (d19103 v h) b35 b189 (neg2 b33) b194 b27 b86 b79
  have b508 : ¬ v 508 := u16x7 (d20276 v h) b25 b35 b8 b410 b375 b409 b374 b27 b189 b194 b192 b187 (neg2 b69) (neg2 b5) (neg2 b6)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d20340 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 58 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u7x0 (d20339 v h) b20 (neg2 b69) b576 b444 (neg2 b6) (neg2 b9)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b35 : v 35 := u9x1 (d19544 v h) (neg2 b411) b444 b5 b291 (neg2 b84) b443 (neg2 b102) b339
  have b27 : v 27 := u7x2 (d18188 v h) b79 b179 b5 b208 (neg2 b69) (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u8x8 (d19575 v h) (neg2 b35) b25 b119 b33 b91 b124 (neg2 b27) b58

theorem d20341 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 219 ∨ v 91 ∨ v 124 ∨ v 119 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 173 ∨ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u8x8 (d19575 v h) (neg2 b35) b25 b119 b33 b91 b124 (neg2 b27) b58

theorem d20342 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 58 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b5 : ¬ v 5 := u7x0 (d20339 v h) b20 (neg2 b69) b576 b444 (neg2 b6) (neg2 b9)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b19 : v 19 := u7x0 (d20340 v h) b20 b58 b576 b444 (neg2 b6) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b35 : ¬ v 35 := u10x0 (d20341 v h) b219 b91 b124 b119 (neg2 b3) b217 (neg2 b173) b58 (neg2 b6)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : v 81 := u5x1 (d18782 v h) b252 b10 b254 b253
  have b78 : ¬ v 78 := u5x1 (d18947 v h) b252 b10 b253 b254
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b543 : ¬ v 543 := u2x0 h.g31.c2708 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b21 : v 21 := u9x2 (d15140 v h) b508 b10 b304 b352 b576 b507 b18 (neg2 b69)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b544 : ¬ v 544 := u6x1 (d19389 v h) (neg2 b21) b148 (neg2 b29) b149 b18
  have b153 : v 153 := u8x4 (d19130 v h) (neg2 b21) b78 b148 b26 b99 (neg2 b29) b18
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b38 : ¬ v 38 := u4x2 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b307 : ¬ v 307 := u3x0 h.g17.c1535 (neg2 b81) b38
  have b355 : ¬ v 355 := u3x0 h.g21.c1907 (neg2 b81) b38
  exact u9x9 (d19651 v h) b310 (neg2 b92) b544 (neg2 b85) b12 b355 b307 b543 b358

theorem d20343 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 58 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u6x0 (d20342 v h) b58 b576 b444 (neg2 b6) (neg2 b9)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b22 : v 22 := u9x0 (d19649 v h) b58 (neg2 b101) b149 (neg2 b29) b243 b18 b4 (neg2 b69)
  have b7 : v 7 := u7x3 (d19850 v h) (neg2 b5) b217 b8 b94 b212 (neg2 b6)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  exact u7x7 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)

theorem d20344 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 5 ∨ v 35 ∨ ¬ v 69 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u9x9 (d19544 v h) (neg2 b411) b35 b444 b5 b291 (neg2 b84) b443 (neg2 b102) b339

theorem d20345 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 259 ∨ v 81 ∨ ¬ v 20 ∨ v 258 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d20346 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 22 ∨ ¬ v 19 ∨ v 118 ∨ v 119 ∨ ¬ v 3 ∨ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u5x5 (d18940 v h) b117 b25 b118 b119 b58

theorem d20347 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 20 ∨ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b7 : ¬ v 7 := u8x0 (d20345 v h) b259 b81 (neg2 b20) b258 (neg2 b137) (neg2 b2) (neg2 b9)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b44 : ¬ v 44 := u7x0 (d20014 v h) b98 b91 b58 b124 (neg2 b20) (neg2 b69)
  have b27 : ¬ v 27 := u8x0 (d20346 v h) (neg2 b22) (neg2 b19) b118 b119 (neg2 b3) b58 (neg2 b6)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b233 : ¬ v 233 := u2x0 h.g13.c1120 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b234 : v 234 := u4x2 (d18865 v h) b44 b233 b232
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b48 : v 48 := u2x1 h.g13.c1125 (neg2 b234)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b43 : ¬ v 43 := u4x2 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b48)
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b79 : ¬ v 79 := u10x0 (d17810 v h) b60 b334 b286 b333 b285 (neg2 b85) b411 b18 b4
  have b59 : v 59 := u8x5 (d15115 v h) b5 b1 b389 b540 (neg2 b377) b444 (neg2 b69)
  have b25 : ¬ v 25 := u8x0 (d19103 v h) b35 b189 (neg2 b33) b194 b27 b86 b79
  exact u2x2 (d18659 v h) (neg2 b59) b25

theorem d20348 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b20 : v 20 := u6x0 (d20342 v h) b58 b576 b444 (neg2 b6) (neg2 b9)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u6x0 (d20343 v h) b58 b576 b444 (neg2 b6) (neg2 b9)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b19 : v 19 := u7x0 (d20344 v h) b5 b35 (neg2 b69) b576 b444 b18
  have b508 : ¬ v 508 := u8x0 (d20347 v h) (neg2 b19) b5 (neg2 b20) b58 b444 (neg2 b6) (neg2 b9)
  have b21 : v 21 := u9x2 (d15140 v h) b508 b10 b304 b352 b576 b507 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b25 : v 25 := u8x1 (d20038 v h) (neg2 b21) (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b44 : ¬ v 44 := u7x0 (d20014 v h) b98 b91 b58 b124 (neg2 b20) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u4x4 (d18801 v h) b394 b393 (neg2 b378) b7

theorem d20349 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 60 ∨ v 27 ∨ v 19 ∨ ¬ v 5 ∨ v 411 ∨ v 575 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b3 : ¬ v 3 := u6x4 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b2)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d20350 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 8 ∨ v 331 ∨ v 283 ∨ ¬ v 3 ∨ v 222 ∨ v 26 ∨ ¬ v 17 ∨ v 4 ∨ v 20 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  exact u7x7 (d19059 v h) b8 b94 (neg2 b3) b217 b20 (neg2 b17) b222

theorem d20351 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 17 ∨ v 19 ∨ ¬ v 68 ∨ v 4 ∨ ¬ v 5 ∨ v 20 ∨ v 411 ∨ v 575 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b93 : ¬ v 93 := u12x0 (d20349 v h) b60 b27 b19 (neg2 b5) b411 b575 b576 (neg2 b2) b444 b18 b10
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  exact u9x9 (d17773 v h) (neg2 b101) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18

theorem d20352 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 5 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u7x2 (d20339 v h) (neg2 b5) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b29 : ¬ v 29 := u14x0 (d20351 v h) (neg2 b17) b19 (neg2 b68) b4 (neg2 b5) b20 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b21 : v 21 := u6x3 (d20152 v h) b20 b19 b508 (neg2 b58) b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b7 : v 7 := u5x1 (d18735 v h) (neg2 b136) b214 b213 b212
  have b33 : v 33 := u8x0 (d20236 v h) b279 b327 b25 (neg2 b87) (neg2 b102) b1 (neg2 b58)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d20353 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ v 26 ∨ ¬ v 19 ∨ v 4 ∨ ¬ v 5 ∨ v 20 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u8x8 (d17767 v h) (neg2 b93) (neg2 b87) (neg2 b101) b26 b283 b331 (neg2 b78) b18

theorem d20355 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 20 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  exact u8x8 (d20129 v h) b87 (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)

theorem d20356 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 19 ∨ ¬ v 68 ∨ ¬ v 5 ∨ v 20 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b173 : ¬ v 173 := u10x0 (d20353 v h) b27 b26 (neg2 b19) b4 (neg2 b5) b20 b444 b18 (neg2 b6)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b94 : v 94 := u6x0 (d20355 v h) b87 (neg2 b19) (neg2 b5) b20 (neg2 b6)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d20357 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u7x2 (d20339 v h) (neg2 b5) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b19 : v 19 := u7x0 (d20352 v h) (neg2 b5) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19)
  have b29 : ¬ v 29 := u8x0 (d20356 v h) (neg2 b19) (neg2 b68) (neg2 b5) b20 b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b33 : v 33 := u8x0 (d20236 v h) b279 b327 b25 (neg2 b87) (neg2 b102) b1 (neg2 b58)
  have b7 : v 7 := u5x1 (d18735 v h) (neg2 b136) b214 b213 b212
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  exact u8x8 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)

theorem d20358 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 19 ∨ v 411 ∨ v 575 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  exact u2x2 (d18655 v h) b26 (neg2 b60)

theorem d20359 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 79 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b94 : ¬ v 94 := u9x0 (d18345 v h) b19 b27 (neg2 b101) b79 b289 b337 b443 b444
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b100 : v 100 := u13x0 (d18357 v h) b19 b292 b340 b27 b189 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  exact u4x4 (d18798 v h) (neg2 b100) b208 b20 b207

theorem d20360 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 86 ∨ v 19 ∨ v 289 ∨ v 337 ∨ v 20 ∨ v 411 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  exact u9x9 (d17882 v h) b19 (neg2 b93) b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443

theorem d20361 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 193 ∨ v 178 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 59 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b27 : v 27 := u11x0 (d20359 v h) (neg2 b101) (neg2 b29) b79 b19 b5 b20 (neg2 b58) b444 b443 (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b102 : ¬ v 102 := u18x2 (d18442 v h) b35 b81 b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b21 : v 21 := u8x6 (d20165 v h) b102 b252 b257 (neg2 b17) b81 (neg2 b3) b10
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b100 : ¬ v 100 := u2x1 h.g12.c1096 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b7 : ¬ v 7 := u3x0 (d18717 v h) (neg2 b11) (neg2 b38)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b12 : v 12 := u9x0 (d18424 v h) b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d20362 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 331 ∨ v 283 ∨ ¬ v 12 ∨ ¬ v 87 ∨ ¬ v 11 ∨ v 592 ∨ v 608 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b333 : v 333 := u10x0 (d18260 v h) (neg2 b87) b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b311 : ¬ v 311 := u5x4 (d18873 v h) (neg2 b87) b316 b313 b31
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  exact u4x4 (d10231 v h) b311 (neg2 b97) b592 b591

theorem d20363 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 11 ∨ v 243 ∨ v 592 ∨ v 33 ∨ v 8 ∨ ¬ v 508 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 17 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b217 : v 217 := u7x3 (d19059 v h) b8 b94 (neg2 b3) b20 (neg2 b17) b222
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b95 : ¬ v 95 := u8x5 (d17745 v h) b33 (neg2 b87) b328 b280 b25 b1 (neg2 b58)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b13 : ¬ v 13 := u14x0 (d20362 v h) b331 b283 (neg2 b12) (neg2 b87) (neg2 b11) b592 b608 (neg2 b101) b26 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b9)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b31 : v 31 := u15x6 (d18279 v h) b13 b283 b331 (neg2 b17) b608 b8 b25 (neg2 b3) b30 b26 b152 b20 (neg2 b101) (neg2 b58)
  exact u23x23 (d18264 v h) b223 b8 b1 (neg2 b17) (neg2 b508) b253 b218 b361 b313 (neg2 b31) b280 b25 (neg2 b3) (neg2 b78) (neg2 b172) (neg2 b27) b20 b243 (neg2 b58) b59 b5 (neg2 b29) b10

theorem d20364 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 592 ∨ v 33 ∨ v 8 ∨ ¬ v 508 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 178 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 17 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 207 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b94 : v 94 := u21x0 (d20363 v h) (neg2 b11) b243 b592 b33 b8 (neg2 b508) b25 (neg2 b27) (neg2 b101) (neg2 b29) (neg2 b3) (neg2 b78) (neg2 b172) b59 (neg2 b17) b5 b20 (neg2 b58) (neg2 b2) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b12 : v 12 := u9x0 (d18424 v h) b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d17773 v h) (neg2 b101) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18

theorem d20365 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 94 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 86 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d17773 v h) (neg2 b101) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18

theorem d20366 (v : Nat → Prop) (h : Inputs v) : v 283 ∨ ¬ v 94 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 86 ∨ ¬ v 379 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b283 : ¬ v 283 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : ¬ v 281 := u6x0 (d18860 v h) (neg2 b86) b286 b18 b283 b285
  have b331 : v 331 := u9x6 (d17773 v h) (neg2 b101) (neg2 b86) b333 b285 b26 b283 (neg2 b78) b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b50 : v 50 := u3x2 h.g8.c759 (neg2 b136) (neg2 b83)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d20367 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 379 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : v 4 := u6x0 (d20365 v h) (neg2 b94) (neg2 b101) b26 (neg2 b86) b18
  have b283 : v 283 := u9x0 (d20366 v h) (neg2 b94) (neg2 b101) b26 (neg2 b86) (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d20368 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 193 ∨ v 178 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 59 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b27 : v 27 := u11x0 (d20359 v h) (neg2 b101) (neg2 b29) b79 b19 b5 b20 (neg2 b58) b444 b443 (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u16x0 (d20361 v h) b81 (neg2 b101) (neg2 b29) b193 b178 (neg2 b3) (neg2 b172) b59 b19 b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b592 : v 592 := u21x1 (d20364 v h) b208 b33 b8 (neg2 b508) b25 (neg2 b27) (neg2 b101) (neg2 b29) b178 (neg2 b3) (neg2 b172) b59 (neg2 b17) b5 b20 (neg2 b58) (neg2 b2) b207 b18 (neg2 b9)
  exact u2x2 h.g36.c3221 (neg2 b592) b65

theorem d20369 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 612 ∨ v 508 ∨ ¬ v 24 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d20370 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 554 ∨ ¬ v 35 ∨ v 81 ∨ v 33 ∨ v 1 ∨ v 508 ∨ v 556 ∨ v 552 ∨ v 94 ∨ v 280 ∨ v 328 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 222 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b217 : v 217 := u7x3 (d19059 v h) b8 b94 (neg2 b3) b20 (neg2 b17) b222
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b95 : ¬ v 95 := u8x5 (d17745 v h) b33 (neg2 b87) b328 b280 b25 b1 (neg2 b58)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b323 : ¬ v 323 := u7x0 (d6397 v h) (neg2 b88) b556 b38 b508 b33 (neg2 b78)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u5x5 (d10478 v h) b25 (neg2 b275) b554 b552 (neg2 b87)

theorem d20371 (v : Nat → Prop) (h : Inputs v) : v 554 ∨ ¬ v 35 ∨ v 10 ∨ v 81 ∨ v 33 ∨ v 1 ∨ v 508 ∨ v 556 ∨ v 552 ∨ v 94 ∨ v 280 ∨ v 328 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 222 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : ¬ v 554 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b8 : v 8 := u21x0 (d20370 v h) b554 (neg2 b35) b81 b33 b1 b508 b556 b552 b94 b280 b328 b25 (neg2 b3) (neg2 b78) b222 (neg2 b17) b20 (neg2 b58) (neg2 b6) b10
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20372 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ v 193 ∨ v 178 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 68 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u11x0 (d20359 v h) (neg2 b101) (neg2 b29) b79 b19 b5 b20 (neg2 b58) b444 b443 (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b94 : ¬ v 94 := u9x0 (d20367 v h) (neg2 b101) b26 (neg2 b86) (neg2 b68) (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b508 : ¬ v 508 := u16x0 (d20368 v h) b208 (neg2 b101) (neg2 b29) b193 b178 (neg2 b3) (neg2 b172) b59 b19 b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b21 : v 21 := u6x3 (d20152 v h) b20 b19 b508 (neg2 b58) b444
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b33 : ¬ v 33 := u11x0 (d20369 v h) b612 b508 (neg2 b24) (neg2 b102) (neg2 b3) (neg2 b17) (neg2 b377) b444 b443 (neg2 b6)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b35 : v 35 := u16x0 (d20361 v h) b81 (neg2 b101) (neg2 b29) b193 b178 (neg2 b3) (neg2 b172) b59 b19 b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b554 : ¬ v 554 := u3x0 h.g32.c2824 (neg2 b365) b32
  exact u20x20 (d20371 v h) b554 (neg2 b35) b10 b81 b33 b1 b508 b556 b552 b94 b280 b328 b25 (neg2 b3) (neg2 b78) b222 (neg2 b17) b20 (neg2 b58) (neg2 b6)

theorem d20373 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ v 253 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 79 ∨ ¬ v 172 ∨ v 59 ∨ v 19 ∨ v 289 ∨ v 337 ∨ v 5 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b102 : ¬ v 102 := u18x2 (d18442 v h) b35 b81 b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  exact u2x2 h.g14.c1219 (neg2 b254) b102

theorem d20374 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 38 ∨ v 30 ∨ ¬ v 12 ∨ ¬ v 87 ∨ v 552 ∨ v 33 ∨ v 25 ∨ ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b1 : v 1 := u8x6 (d20236 v h) b33 b279 b327 b25 (neg2 b87) (neg2 b102) (neg2 b58)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b11 : ¬ v 11 := u4x1 h.g0.c5 (neg2 b1) (neg2 b3) (neg2 b12)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b305 : ¬ v 305 := u5x0 (d18839 v h) b310 b307 (neg2 b94) b30
  have b353 : ¬ v 353 := u5x0 (d18840 v h) b358 b355 b30 (neg2 b94)
  have b554 : v 554 := u5x1 (d10151 v h) b305 b552 b551 (neg2 b87)
  exact u2x2 h.g32.c2817 (neg2 b554) b353

theorem d20375 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 4 ∨ ¬ v 87 ∨ ¬ v 94 ∨ v 26 ∨ ¬ v 78 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  exact u7x7 (d18754 v h) (neg2 b87) b4 (neg2 b94) b334 b286 (neg2 b78) b26

theorem d20376 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 88 ∨ ¬ v 12 ∨ ¬ v 87 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 27 ∨ ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b102 : ¬ v 102 := u11x0 (d20374 v h) b38 b30 (neg2 b12) (neg2 b87) b552 b33 b25 (neg2 b94) (neg2 b3) (neg2 b58)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b16 : v 16 := u13x0 (d18584 v h) (neg2 b87) b33 (neg2 b35) (neg2 b88) (neg2 b95) b25 b1 (neg2 b78) (neg2 b508) (neg2 b58) (neg2 b94) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  exact u7x7 (d18585 v h) b15 b32 (neg2 b87) b25 b1 (neg2 b58) (neg2 b94)

theorem d20377 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 27 ∨ v 101 ∨ v 26 ∨ ¬ v 29 ∨ v 178 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 59 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u17x0 (d20373 v h) b81 b253 (neg2 b27) (neg2 b29) b79 (neg2 b172) b59 b19 b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6) b10
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b102 : ¬ v 102 := u11x0 (d20374 v h) b38 b30 (neg2 b12) (neg2 b87) b552 b33 b25 (neg2 b94) (neg2 b3) (neg2 b58)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b11 : ¬ v 11 := u12x0 (d20376 v h) (neg2 b88) (neg2 b12) (neg2 b87) (neg2 b35) (neg2 b508) (neg2 b27) (neg2 b94) (neg2 b3) (neg2 b78) (neg2 b58) (neg2 b6)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u5x1 (d18901 v h) b178 b5 b177 b79
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b4 : v 4 := u7x1 (d20375 v h) (neg2 b100) (neg2 b87) (neg2 b94) b26 (neg2 b78) b18
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  exact u13x13 (d18584 v h) b16 (neg2 b87) b33 (neg2 b35) (neg2 b88) (neg2 b95) b25 b1 (neg2 b78) (neg2 b508) (neg2 b58) (neg2 b94) (neg2 b27)

theorem d20378 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 584 ∨ v 508 ∨ ¬ v 27 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 17 ∨ v 19 ∨ v 5 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b81 : v 81 := u17x1 (d20373 v h) b35 b253 (neg2 b27) (neg2 b29) b79 (neg2 b172) b59 b19 b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6) b10
  have b95 : ¬ v 95 := u8x2 (d18419 v h) b39 b584 b35 b508 (neg2 b58) b443 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d20379 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 93 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 68 ∨ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : ¬ v 101 := u14x0 (d20372 v h) (neg2 b29) b193 b178 (neg2 b172) b59 (neg2 b68) b19 b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b27 : v 27 := u12x0 (d18441 v h) b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b508 : ¬ v 508 := u18x0 (d20377 v h) (neg2 b27) b101 b26 (neg2 b29) b178 (neg2 b3) (neg2 b172) b59 b19 b5 b20 (neg2 b58) (neg2 b2) b444 b18 (neg2 b6) b10
  have b21 : v 21 := u6x3 (d20152 v h) b20 b19 b508 (neg2 b58) b444
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b33 : ¬ v 33 := u19x0 (d20378 v h) b584 b508 (neg2 b27) (neg2 b23) (neg2 b29) (neg2 b3) b79 (neg2 b78) (neg2 b172) b59 (neg2 b17) b19 b5 (neg2 b58) b444 b443 (neg2 b6) b10
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b35 : v 35 := u17x0 (d20373 v h) b81 b253 (neg2 b27) (neg2 b29) b79 (neg2 b172) b59 b19 b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6) b10
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b102 : ¬ v 102 := u8x5 (d20236 v h) b33 b279 b327 b25 (neg2 b87) b1 (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b323 : ¬ v 323 := u7x0 (d6397 v h) (neg2 b88) b556 b38 b508 b33 (neg2 b78)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b586 : v 586 := u5x2 (d10484 v h) (neg2 b275) b33 (neg2 b95) b584
  have b39 : ¬ v 39 := u4x1 h.g6.c521 (neg2 b35) (neg2 b43) (neg2 b47)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  exact u2x2 h.g36.c3155 (neg2 b586) b359

theorem d20380 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 218 ∨ v 219 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 172 ∨ v 19 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b35 : v 35 := u10x0 (d18749 v h) (neg2 b102) b443 b289 b19 (neg2 b94) b444 b337 b27 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d20381 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 27 ∨ v 253 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 172 ∨ ¬ v 68 ∨ v 19 ∨ v 289 ∨ v 337 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b81 : v 81 := u14x1 (d18595 v h) b35 b29 (neg2 b102) b289 b337 b443 (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b6) b10
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d20382 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u6x5 (d14728 v h) b19 b411 b444 b576 b18
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b93 : ¬ v 93 := u12x0 (d20360 v h) (neg2 b86) b19 b289 b337 b20 b411 b575 b576 b444 b18 (neg2 b6)
  have b29 : ¬ v 29 := u12x0 (d20379 v h) b93 (neg2 b172) b59 (neg2 b68) b19 b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b21 : v 21 := u6x3 (d20152 v h) b20 b19 b508 (neg2 b58) b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b27 : v 27 := u12x0 (d20380 v h) b218 b219 (neg2 b102) (neg2 b94) (neg2 b172) b19 b289 b337 b444 b443 (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b35 : v 35 := u15x0 (d20381 v h) (neg2 b27) b253 b29 (neg2 b78) (neg2 b172) (neg2 b68) b19 b289 b337 (neg2 b377) b444 b443 (neg2 b6) b10
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b87 : ¬ v 87 := u8x4 (d20236 v h) b33 b279 b327 b25 (neg2 b102) b1 (neg2 b58)
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d20383 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 253 ∨ v 81 ∨ v 148 ∨ v 149 ∨ v 223 ∨ v 26 ∨ ¬ v 19 ∨ v 20 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20384 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 253 ∨ v 81 ∨ ¬ v 93 ∨ v 27 ∨ v 179 ∨ ¬ v 102 ∨ v 213 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d20385 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 79 ∨ v 27 ∨ v 179 ∨ v 189 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d20386 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 219 ∨ ¬ v 68 ∨ ¬ v 78 ∨ ¬ v 93 ∨ v 27 ∨ ¬ v 102 ∨ v 100 ∨ v 218 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 5 ∨ v 548 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b4 : v 4 := u14x12 (d17780 v h) (neg2 b101) b100 b8 b27 b5 b26 (neg2 b29) (neg2 b78) b444 b443 (neg2 b68) b18 (neg2 b9)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d20387 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 81 ∨ ¬ v 93 ∨ v 27 ∨ v 94 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : ¬ v 253 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u16x0 (d20384 v h) b253 b81 (neg2 b93) b27 b179 (neg2 b102) b213 b208 (neg2 b101) (neg2 b29) (neg2 b19) b5 b20 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d20388 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 173 ∨ v 27 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b253 : v 253 := u15x0 (d20387 v h) b81 (neg2 b93) b27 b94 (neg2 b101) b17 (neg2 b29) (neg2 b19) b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b31 : v 31 := u10x1 (d18055 v h) b23 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  exact u8x8 (d18266 v h) (neg2 b311) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59

theorem d20389 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 40 ∨ v 612 ∨ v 508 ∨ ¬ v 93 ∨ v 27 ∨ v 94 ∨ v 334 ∨ v 286 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 29 ∨ v 5 ∨ v 20 ∨ v 507 ∨ ¬ v 379 ∨ v 411 ∨ v 576 ∨ v 207 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b21 : v 21 := u9x2 (d15140 v h) b508 b10 b304 b352 b576 b507 b18 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b4 : v 4 := u10x9 (d17810 v h) (neg2 b79) b60 b334 b286 b333 b285 (neg2 b85) b411 b18
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b37 : ¬ v 37 := u4x2 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b40)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20390 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 173 ∨ v 27 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u12x0 (d20388 v h) (neg2 b173) b27 b94 (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : v 81 := u15x1 (d20387 v h) b253 (neg2 b93) b27 b94 (neg2 b101) b17 (neg2 b29) (neg2 b19) b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b69 : ¬ v 69 := u22x0 (d20389 v h) (neg2 b40) b612 b508 (neg2 b93) b27 b94 b334 b286 (neg2 b101) (neg2 b3) b60 (neg2 b29) b5 b20 b507 (neg2 b379) b411 b576 b207 b18 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b147 : ¬ v 147 := u2x0 h.g9.c800 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  exact u19x19 (d20386 v h) (neg2 b33) b219 (neg2 b68) (neg2 b78) (neg2 b93) b27 (neg2 b102) b100 b218 (neg2 b101) (neg2 b3) (neg2 b29) (neg2 b19) b5 b548 (neg2 b58) b444 (neg2 b6) (neg2 b9)

theorem d20391 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b508 : ¬ v 508 := u12x0 (d20388 v h) (neg2 b173) b27 b94 (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b35 : v 35 := u12x0 (d20390 v h) (neg2 b173) b27 b94 (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b69 : ¬ v 69 := u4x3 (d19384 v h) b33 (neg2 b21) b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b253 : v 253 := u15x0 (d20387 v h) b81 (neg2 b93) b27 b94 (neg2 b101) b17 (neg2 b29) (neg2 b19) b5 b20 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b147 : ¬ v 147 := u2x0 h.g9.c800 (neg2 b86)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b4 : v 4 := u14x12 (d17780 v h) (neg2 b101) b100 b8 b27 b5 b26 (neg2 b29) (neg2 b78) b444 b443 (neg2 b68) b18 (neg2 b9)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  exact u5x5 (d18852 v h) b316 (neg2 b311) b23 b313 (neg2 b86)

theorem d20392 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u11x0 (d20391 v h) b27 b94 (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b33 : ¬ v 33 := u19x0 (d20386 v h) b219 (neg2 b68) (neg2 b78) (neg2 b93) b27 (neg2 b102) b100 b218 (neg2 b101) (neg2 b3) (neg2 b29) (neg2 b19) b5 b548 (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u15x1 (d18312 v h) (neg2 b86) b223 b218 (neg2 b19) (neg2 b78) b280 b328 (neg2 b3) b252 b217 b20 (neg2 b58) (neg2 b6) b10
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18032 v h) (neg2 b86) b23 b364 b316 b361 b313 b576 (neg2 b93) b575

theorem d20393 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 93 ∨ v 280 ∨ v 328 ∨ v 21 ∨ v 223 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 576 ∨ ¬ v 2 ∨ v 207 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b1 : v 1 := u7x0 (d19774 v h) b328 (neg2 b58) b280 b327 b279 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b78 : ¬ v 78 := u7x1 (d19601 v h) b26 (neg2 b101) b333 b285 b4 (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b253 : v 253 := u12x1 (d20383 v h) b78 b81 b148 b149 b223 b26 (neg2 b19) b20 b18 (neg2 b6) b10
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d20394 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 8 ∨ v 94 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20395 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ v 327 ∨ v 279 ∨ ¬ v 93 ∨ v 25 ∨ ¬ v 27 ∨ v 243 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b1 : v 1 := u12x5 (d17814 v h) b280 (neg2 b87) b279 b327 b25 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u8x8 (d17767 v h) (neg2 b93) (neg2 b87) (neg2 b101) b26 b283 b331 (neg2 b78) b18

theorem d20396 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ ¬ v 173 ∨ ¬ v 27 ∨ v 243 ∨ v 223 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b78 : v 78 := u12x0 (d20383 v h) b253 b81 b148 b149 b223 b26 (neg2 b19) b20 b18 (neg2 b6) b10
  have b87 : ¬ v 87 := u16x0 (d20395 v h) (neg2 b78) b327 b279 (neg2 b93) b25 (neg2 b27) b243 (neg2 b101) (neg2 b3) b26 (neg2 b29) b5 (neg2 b58) (neg2 b2) b18
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b317 : ¬ v 317 := u3x1 h.g24.c2189 (neg2 b413) b16
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d20397 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 327 ∨ v 279 ∨ ¬ v 93 ∨ v 25 ∨ ¬ v 27 ∨ v 243 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b78 : ¬ v 78 := u16x1 (d20395 v h) (neg2 b87) b327 b279 (neg2 b93) b25 (neg2 b27) b243 (neg2 b101) (neg2 b3) b26 (neg2 b29) b5 (neg2 b58) (neg2 b2) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  exact u2x2 h.g8.c752 (neg2 b136) b78

theorem d20398 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 27 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 5 ∨ v 20 ∨ ¬ v 58 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b87 : ¬ v 87 := u15x0 (d20397 v h) b327 b279 (neg2 b93) b25 (neg2 b27) b243 (neg2 b101) (neg2 b3) b26 (neg2 b29) b5 (neg2 b58) (neg2 b2) b18
  have b8 : v 8 := u6x1 (d20394 v h) b87 b94 (neg2 b19) b20 (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b508 : ¬ v 508 := u20x1 (d20396 v h) b35 (neg2 b173) (neg2 b27) b243 b223 (neg2 b101) (neg2 b3) b26 (neg2 b29) (neg2 b19) b5 b20 (neg2 b58) b576 (neg2 b2) b444 b18 (neg2 b6) b10
  exact u7x7 (d17801 v h) b33 b5 b508 b444 b21 (neg2 b58) b443

theorem d20399 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 578 ∨ v 608 ∨ v 16 ∨ ¬ v 27 ∨ ¬ v 101 ∨ v 60 ∨ ¬ v 19 ∨ v 607 ∨ v 411 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20400 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ ¬ v 95 ∨ ¬ v 14 ∨ v 612 ∨ v 584 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 102 ∨ v 17 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b33 : v 33 := u9x1 (d18452 v h) (neg2 b287) b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d20401 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 11 ∨ ¬ v 95 ∨ v 219 ∨ v 25 ∨ ¬ v 102 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b1 : v 1 := u8x6 (d20236 v h) b33 b279 b327 b25 (neg2 b87) (neg2 b102) (neg2 b58)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d20402 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u10x0 (d20392 v h) b94 (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b173 : ¬ v 173 := u17x0 (d20398 v h) (neg2 b27) b94 (neg2 b101) (neg2 b3) b26 (neg2 b29) (neg2 b19) b5 b20 (neg2 b58) b576 (neg2 b2) b444 b18 (neg2 b6) b10
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b584 : ¬ v 584 := u6x0 (d18633 v h) b254 b252 (neg2 b27) (neg2 b6) b10
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b93 : ¬ v 93 := u14x0 (d20399 v h) b578 b608 b16 (neg2 b27) (neg2 b101) b60 (neg2 b19) b607 b411 b575 b576 b444 b18
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b35 : ¬ v 35 := u12x0 (d20401 v h) (neg2 b11) (neg2 b95) b219 b25 (neg2 b102) b94 (neg2 b3) (neg2 b19) b20 (neg2 b58) (neg2 b6)
  have b508 : ¬ v 508 := u16x1 (d20400 v h) b35 (neg2 b95) (neg2 b14) b612 b584 (neg2 b172) b59 (neg2 b102) b17 (neg2 b3) b5 (neg2 b58) b444 b443 (neg2 b6)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d20403 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 94 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 379 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u9x9 (d20367 v h) (neg2 b94) (neg2 b101) b26 (neg2 b86) (neg2 b68) (neg2 b379) (neg2 b2) b18 (neg2 b9)

theorem d20404 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b94 : v 94 := u9x0 (d20402 v h) (neg2 b101) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b173 : v 173 := u8x0 (d20403 v h) (neg2 b94) (neg2 b101) b26 (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u15x0 (d20397 v h) b327 b279 (neg2 b93) b25 (neg2 b27) b243 (neg2 b101) (neg2 b3) b26 (neg2 b29) b5 (neg2 b58) (neg2 b2) b18
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b69 : ¬ v 69 := u20x0 (d20393 v h) (neg2 b93) b280 b328 b21 b223 b208 (neg2 b101) (neg2 b3) b26 (neg2 b19) b5 b20 (neg2 b58) b576 (neg2 b2) b207 b18 (neg2 b6) b10
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b86 : ¬ v 86 := u9x3 (d20367 v h) (neg2 b94) (neg2 b101) b26 (neg2 b68) (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b578 : v 578 := u14x1 (d20399 v h) (neg2 b93) b608 b16 (neg2 b27) (neg2 b101) b60 (neg2 b19) b607 b411 b575 b576 b444 b18
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b23 : v 23 := u6x1 (d17660 v h) (neg2 b578) b17 b444 (neg2 b58) b443
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u3x3 h.g24.c2188 (neg2 b413) (neg2 b311) b14

theorem d20405 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 102 ∨ v 218 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 94 ∨ v 219 ∨ v 17 ∨ ¬ v 3 ∨ v 289 ∨ v 337 ∨ v 5 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b89 : v 89 := u5x1 (d18883 v h) (neg2 b287) b291 b292 b289
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b560 : v 560 := u4x3 (d10464 v h) b41 (neg2 b323) (neg2 b89)
  exact u2x2 (d18703 v h) (neg2 b560) b44

theorem d20406 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 35 ∨ v 584 ∨ ¬ v 27 ∨ ¬ v 102 ∨ ¬ v 16 ∨ v 252 ∨ ¬ v 172 ∨ v 59 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b33 : v 33 := u9x1 (d18452 v h) (neg2 b287) b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u3x3 h.g36.c3162 (neg2 b586) (neg2 b365) b40

theorem d20407 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 584 ∨ v 21 ∨ ¬ v 27 ∨ ¬ v 102 ∨ ¬ v 16 ∨ v 252 ∨ ¬ v 172 ∨ v 59 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b508 : ¬ v 508 := u18x0 (d20406 v h) b35 b584 (neg2 b27) (neg2 b102) (neg2 b16) b252 (neg2 b172) b59 b17 (neg2 b3) (neg2 b29) b5 (neg2 b58) b444 b443 (neg2 b6) b10
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d20408 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b101 : ¬ v 101 := u8x0 (d20404 v h) (neg2 b3) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b27 : v 27 := u16x0 (d20405 v h) (neg2 b102) b218 (neg2 b172) b59 (neg2 b94) b219 b17 (neg2 b3) b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b35 : v 35 := u18x0 (d20407 v h) b584 b21 (neg2 b27) (neg2 b102) (neg2 b16) b252 (neg2 b172) b59 b17 (neg2 b3) (neg2 b29) b5 (neg2 b58) b444 b443 (neg2 b6) b10
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  exact u11x11 (d20374 v h) (neg2 b102) b38 b30 (neg2 b12) (neg2 b87) b552 b33 b25 (neg2 b94) (neg2 b3) (neg2 b58)

theorem d20409 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b3 : ¬ v 3 := u7x0 (d20408 v h) (neg2 b29) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : v 17 := u6x0 (d15831 v h) (neg2 b58) b18 b3 b444 b60
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b27 : ¬ v 27 := u4x2 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b30)
  have b79 : v 79 := u9x1 (d20385 v h) b86 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b7 : v 7 := u11x1 (d20332 v h) b27 (neg2 b13) b20 (neg2 b173) b187 (neg2 b85) (neg2 b58) b444 b443 (neg2 b9)
  have b4 : v 4 := u10x9 (d17810 v h) (neg2 b79) b60 b334 b286 b333 b285 (neg2 b85) b411 b18
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d20410 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 16 ∨ ¬ v 27 ∨ v 253 ∨ ¬ v 3 ∨ ¬ v 68 ∨ v 29 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b81 : v 81 := u8x0 (d19632 v h) b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b40)
  exact u3x3 h.g7.c619 (neg2 b68) (neg2 b81) b33

theorem d20411 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b5 : ¬ v 5 := u6x0 (d20357 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b19 : v 19 := u6x0 (d20382 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b29 : ¬ v 29 := u6x0 (d20409 v h) b20 b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b27 : v 27 := u16x0 (d20405 v h) (neg2 b102) b218 (neg2 b172) b59 (neg2 b94) b219 b17 (neg2 b3) b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6)
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b35 : v 35 := u12x0 (d20410 v h) (neg2 b16) (neg2 b27) b253 (neg2 b3) (neg2 b68) b29 (neg2 b377) b444 b443 (neg2 b6) b10
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b262 : v 262 := u5x3 (d18793 v h) b264 b81 b263 b29
  exact u2x2 h.g14.c1242 (neg2 b262) (neg2 b87)

theorem d20412 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 548 ∨ ¬ v 86 ∨ v 19 ∨ ¬ v 58 ∨ v 576 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u7x3 (d19897 v h) (neg2 b287) b576 b19 b548 b17 (neg2 b58)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d20413 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 94 ∨ v 334 ∨ v 87 ∨ v 19 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : v 7 := u6x5 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b87
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b63 : v 63 := u8x1 (d20154 v h) b35 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : v 17 := u8x0 (d20412 v h) b548 (neg2 b86) b19 (neg2 b58) b576 b444 b443
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b333 : v 333 := u6x1 (d18825 v h) (neg2 b329) b331 b18 (neg2 b86) b334
  exact u3x3 h.g19.c1741 (neg2 b333) (neg2 b95) b34

theorem d20414 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 21 ∨ v 60 ∨ ¬ v 20 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b429 : ¬ v 429 := u8x0 (d17314 v h) b443 b18 (neg2 b21) b8 (neg2 b20) (neg2 b378) b444
  have b430 : ¬ v 430 := u8x0 (d17324 v h) b443 b18 (neg2 b21) b8 (neg2 b20) (neg2 b378) b444
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d20415 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ v 19 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x5 (d14728 v h) b19 b411 b444 b576 b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b94 : ¬ v 94 := u9x0 (d20367 v h) (neg2 b101) b26 (neg2 b86) (neg2 b68) (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b5 : ¬ v 5 := u10x0 (d20413 v h) b94 b334 b87 b19 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b100 : v 100 := u13x0 (d18357 v h) b19 b292 b340 b27 b189 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b21 : v 21 := u3x1 (d18796 v h) (neg2 b100) b243
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b214 : v 214 := u5x2 (d18735 v h) (neg2 b136) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b429 : v 429 := u12x1 (d17368 v h) b18 (neg2 b21) (neg2 b86) b138 (neg2 b68) b59 (neg2 b8) (neg2 b20) b7 (neg2 b378) b444
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b606 : v 606 := u6x5 (d10260 v h) (neg2 b281) b18 (neg2 b100) b604 b603
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d20416 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 333 ∨ v 101 ∨ v 217 ∨ v 212 ∨ v 19 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : v 7 := u7x5 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b212
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b63 : v 63 := u8x1 (d20154 v h) b35 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : v 17 := u8x0 (d20412 v h) b548 (neg2 b86) b19 (neg2 b58) b576 b444 b443
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u6x6 (d18825 v h) (neg2 b329) b333 b331 b18 (neg2 b86) b334

theorem d20417 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 19 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : ¬ v 101 := u9x0 (d20415 v h) (neg2 b29) b19 b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b5 : ¬ v 5 := u11x0 (d20416 v h) b333 b101 b217 b212 b19 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b93 : v 93 := u12x2 (d18441 v h) b27 b19 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b17 : v 17 := u12x5 (d18613 v h) (neg2 b29) (neg2 b86) (neg2 b94) b79 (neg2 b58) b27 b443 b444 b19 b5 (neg2 b9)
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d20418 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 101 ∨ v 63 ∨ v 60 ∨ v 217 ∨ v 212 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : v 7 := u7x5 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b212
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  exact u8x8 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)

theorem d20419 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b29 : ¬ v 29 := u8x0 (d20417 v h) b19 b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b5 : ¬ v 5 := u11x0 (d20418 v h) b101 b63 b60 b217 b212 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b35 : v 35 := u10x5 (d18741 v h) b339 (neg2 b86) b289 b337 (neg2 b102) b443 b19 b444 b291
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  exact u7x7 (d17801 v h) b33 b5 b508 b444 b21 (neg2 b58) b443

theorem d20420 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 101 ∨ v 26 ∨ v 4 ∨ v 27 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u8x8 (d17767 v h) (neg2 b93) (neg2 b87) (neg2 b101) b26 b283 b331 (neg2 b78) b18

theorem d20421 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 26 ∨ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 27 ∨ ¬ v 379 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b87 : ¬ v 87 := u6x0 (d20420 v h) (neg2 b101) b26 b4 b27 b18
  have b94 : v 94 := u6x1 (d19920 v h) (neg2 b5) (neg2 b6) b8 b87 b7
  have b173 : v 173 := u8x0 (d20403 v h) (neg2 b94) (neg2 b101) b26 (neg2 b379) (neg2 b2) b18 (neg2 b9)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d20422 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 7 ∨ ¬ v 5 ∨ v 8 ∨ v 27 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u7x7 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b7 b212

theorem d20423 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 19 ∨ v 27 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b101 : v 101 := u8x0 (d20422 v h) b7 (neg2 b5) b8 b27 b444 b443 (neg2 b6)
  have b26 : v 26 := u10x1 (d20421 v h) (neg2 b101) b7 (neg2 b5) b8 b27 (neg2 b379) (neg2 b2) (neg2 b6) (neg2 b9)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : ¬ v 94 := u3x1 (d19526 v h) (neg2 b101) b29
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d20424 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 259 ∨ ¬ v 93 ∨ v 149 ∨ v 334 ∨ v 286 ∨ v 21 ∨ v 60 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 411 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  have b147 : v 147 := u5x0 (d18876 v h) b148 b18 b149 (neg2 b79)
  have b257 : v 257 := u5x1 (d18781 v h) (neg2 b79) b259 b21 b258
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b4 : v 4 := u10x9 (d17810 v h) (neg2 b79) b60 b334 b286 b333 b285 (neg2 b85) b411 b18
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  exact u4x4 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d20425 (v : Nat → Prop) (h : Inputs v) : v 259 ∨ ¬ v 93 ∨ v 208 ∨ ¬ v 101 ∨ v 26 ∨ ¬ v 29 ∨ v 5 ∨ v 17 ∨ v 8 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b259 : ¬ v 259 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b79 : ¬ v 79 := u13x0 (d20424 v h) b259 (neg2 b93) b149 b334 b286 b21 b60 b17 (neg2 b3) (neg2 b20) b411 b18
  have b69 : ¬ v 69 := u7x5 (d18188 v h) b79 b179 b27 b5 b208 (neg2 b9)
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b147 : ¬ v 147 := u2x0 h.g9.c800 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b81 : v 81 := u5x1 (d18780 v h) b257 b21 b258 b259
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b4 : v 4 := u14x12 (d17780 v h) (neg2 b101) b100 b8 b27 b5 b26 (neg2 b29) (neg2 b78) b444 b443 (neg2 b68) b18 (neg2 b9)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  exact u4x4 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d20426 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 94 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u7x0 (d20419 v h) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b5 : ¬ v 5 := u7x0 (d20423 v h) (neg2 b19) b27 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b259 : v 259 := u16x0 (d20425 v h) (neg2 b93) b208 (neg2 b101) b26 (neg2 b29) b5 b17 b8 b27 (neg2 b3) (neg2 b20) (neg2 b58) b444 b18 (neg2 b9)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b85 : ¬ v 85 := u2x1 h.g12.c1076 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b4 : v 4 := u6x3 (d20420 v h) (neg2 b87) (neg2 b101) b26 b27 b18
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b79 : ¬ v 79 := u5x4 (d18876 v h) b147 b148 b18 b149
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d20427 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u7x0 (d20419 v h) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b5 : ¬ v 5 := u7x0 (d20423 v h) (neg2 b19) b27 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b93 : ¬ v 93 := u10x0 (d20426 v h) b94 (neg2 b101) (neg2 b29) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d20428 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u9x0 (d20427 v h) (neg2 b101) (neg2 b29) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b173 : v 173 := u8x0 (d20403 v h) (neg2 b94) (neg2 b101) b26 (neg2 b379) (neg2 b2) b18 (neg2 b9)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d20429 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 578 ∨ v 23 ∨ v 60 ∨ v 411 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d20430 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u7x0 (d20419 v h) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u7x0 (d20423 v h) (neg2 b19) b27 b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b101 : ¬ v 101 := u8x0 (d20428 v h) (neg2 b29) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b93 : ¬ v 93 := u9x0 (d20429 v h) b578 b23 b60 b411 b575 b576 b444 b18
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b81 : v 81 := u5x1 (d18780 v h) b257 b21 b258 b259
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  exact u13x13 (d18632 v h) b584 b35 (neg2 b33) (neg2 b95) b61 b17 b508 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b9)

theorem d20431 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b19 : v 19 := u7x0 (d20419 v h) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b5 : ¬ v 5 := u7x0 (d20423 v h) (neg2 b19) b27 b576 b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b29 : ¬ v 29 := u7x0 (d20430 v h) b27 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d20432 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 243 ∨ v 19 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x5 (d14728 v h) b19 b411 b444 b576 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b548 : v 548 := u8x1 (d20412 v h) b17 (neg2 b86) b19 (neg2 b58) b576 b444 b443
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b21 : v 21 := u3x1 (d18796 v h) (neg2 b100) b243
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b81 : v 81 := u18x1 (d18442 v h) b35 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  exact u3x3 h.g7.c619 (neg2 b68) (neg2 b81) b33

theorem d20433 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 19 ∨ v 60 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 576 ∨ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b69 : ¬ v 69 := u6x5 (d14728 v h) b19 b411 b444 b576 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b508 : v 508 := u7x2 (d17801 v h) b33 b5 b444 b21 (neg2 b58) b443
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u8x8 (d18996 v h) b550 (neg2 b287) b19 b548 b578 b576 b547 b575

theorem d20434 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 100 ∨ v 219 ∨ ¬ v 95 ∨ v 61 ∨ ¬ v 548 ∨ v 17 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  have b584 : v 584 := u13x0 (d18632 v h) b35 (neg2 b33) (neg2 b95) b61 b17 b508 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b9)
  exact u2x2 h.g36.c3138 (neg2 b584) b65

theorem d20435 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u9x0 (d20358 v h) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : ¬ v 17 := u11x0 (d20433 v h) b19 b60 b5 (neg2 b3) (neg2 b20) (neg2 b58) b576 b444 b18 b10
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b548 : v 548 := u8x1 (d20412 v h) b17 (neg2 b86) b19 (neg2 b58) b576 b444 b443
  have b243 : v 243 := u9x1 (d20432 v h) b17 b19 (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b101 : ¬ v 101 := u8x2 (d20403 v h) b173 (neg2 b94) b26 (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b8 : v 8 := u14x0 (d20434 v h) (neg2 b100) b219 (neg2 b95) b61 (neg2 b548) b17 (neg2 b86) (neg2 b29) (neg2 b27) b576 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u10x10 (d18742 v h) (neg2 b86) b339 b444 b19 b292 b291 b340 b289 b443 b337

theorem d20436 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 94 ∨ ¬ v 101 ∨ v 608 ∨ v 8 ∨ ¬ v 19 ∨ v 5 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 576 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b87 : ¬ v 87 := u15x0 (d20397 v h) b327 b279 (neg2 b93) b25 (neg2 b27) b243 (neg2 b101) (neg2 b3) b26 (neg2 b29) b5 (neg2 b58) (neg2 b2) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d20437 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u7x0 (d20435 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : ¬ v 93 := u17x0 (d20436 v h) b94 (neg2 b101) b608 b8 (neg2 b19) b5 b26 (neg2 b29) (neg2 b27) (neg2 b3) (neg2 b58) b576 (neg2 b2) b444 b18 (neg2 b6)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b287 : ¬ v 287 := u2x1 h.g23.c2088 (neg2 b389)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b508 : v 508 := u10x7 (d18747 v h) b304 (neg2 b95) b301 b349 b37 b21 b352 (neg2 b86) b507
  have b61 : v 61 := u11x5 (d18409 v h) b287 b340 b17 (neg2 b3) b339 (neg2 b172) b337 b443 b444 (neg2 b6)
  exact u3x3 h.g29.c2555 (neg2 b508) (neg2 b61) b35

theorem d20438 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 93 ∨ ¬ v 94 ∨ ¬ v 101 ∨ v 608 ∨ v 17 ∨ v 25 ∨ ¬ v 58 ∨ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b359 : ¬ v 359 := u3x1 h.g38.c3418 (neg2 b610) b31
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d20439 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u7x0 (d20435 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b94 : v 94 := u8x0 (d20437 v h) (neg2 b101) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b173 : v 173 := u8x0 (d20403 v h) (neg2 b94) (neg2 b101) b26 (neg2 b379) (neg2 b2) b18 (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b31 : v 31 := u9x0 (d20438 v h) (neg2 b93) (neg2 b94) (neg2 b101) b608 b17 b25 (neg2 b58) b576
  have b23 : ¬ v 23 := u4x1 h.g3.c325 (neg2 b19) (neg2 b27) (neg2 b31)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  exact u9x9 (d20429 v h) (neg2 b93) b578 b23 b60 b411 b575 b576 b444 b18

theorem d20440 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 93 ∨ v 17 ∨ v 60 ∨ ¬ v 58 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  exact u9x9 (d20429 v h) (neg2 b93) b578 b23 b60 b411 b575 b576 b444 b18

theorem d20441 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 78 ∨ v 219 ∨ v 21 ∨ v 17 ∨ ¬ v 19 ∨ v 60 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b23 : v 23 := u8x0 (d20440 v h) (neg2 b93) b17 b60 (neg2 b58) b576 b444 b18
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b87 : ¬ v 87 := u9x1 (d17757 v h) b31 b361 b313 b316 b364 (neg2 b93) b576 b575
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d20442 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b19 : v 19 := u7x0 (d20435 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b101 : ¬ v 101 := u7x0 (d20439 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b93 : ¬ v 93 := u14x0 (d20441 v h) (neg2 b78) b219 b21 b17 (neg2 b19) b60 (neg2 b27) (neg2 b20) (neg2 b58) b576 b444 b18 (neg2 b6)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b508 : v 508 := u10x7 (d18747 v h) b304 (neg2 b95) b301 b349 b37 b21 b352 (neg2 b86) b507
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  exact u2x2 h.g23.c2088 (neg2 b389) (neg2 b287)

theorem d20443 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 22 ∨ ¬ v 38 ∨ ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 172 ∨ v 21 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 29 ∨ v 59 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b508 : v 508 := u10x7 (d18747 v h) b304 (neg2 b95) b301 b349 b37 b21 b352 (neg2 b86) b507
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2088 (neg2 b389) (neg2 b287)

theorem d20444 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 22 ∨ v 340 ∨ v 339 ∨ ¬ v 172 ∨ v 21 ∨ v 17 ∨ v 35 ∨ v 5 ∨ v 59 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ v 443 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d20445 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b19 : v 19 := u7x0 (d20435 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b243 : v 243 := u7x0 (d20442 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b101 : ¬ v 101 := u7x0 (d20439 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b93 : ¬ v 93 := u14x0 (d20441 v h) (neg2 b78) b219 b21 b17 (neg2 b19) b60 (neg2 b27) (neg2 b20) (neg2 b58) b576 b444 b18 (neg2 b6)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b11 : ¬ v 11 := u17x0 (d20443 v h) b22 (neg2 b38) (neg2 b102) (neg2 b95) (neg2 b172) b21 b17 b35 b5 (neg2 b29) b59 (neg2 b3) (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b508 : ¬ v 508 := u15x0 (d20444 v h) b22 b340 b339 (neg2 b172) b21 b17 b35 b5 b59 (neg2 b3) (neg2 b58) b444 b443 (neg2 b6)
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d20446 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : v 19 := u7x0 (d20435 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b101 : ¬ v 101 := u7x0 (d20439 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b243 : v 243 := u7x0 (d20442 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b102 : ¬ v 102 := u7x0 (d20445 v h) (neg2 b29) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b81 : v 81 := u8x0 (d18436 v h) b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b584 : ¬ v 584 := u6x0 (d18633 v h) b254 b252 (neg2 b27) (neg2 b6) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d20447 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u6x0 (d20446 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b212 : v 212 := u11x5 (d20418 v h) (neg2 b5) b101 b63 b60 b217 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u2x2 h.g12.c1063 (neg2 b212) b11

theorem d20448 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 5 ∨ v 193 ∨ v 19 ∨ v 29 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  exact u20x20 (d18638 v h) b35 b193 b179 (neg2 b102) b303 b351 b29 b21 b79 b508 (neg2 b172) b263 (neg2 b58) (neg2 b27) b443 b444 b19 b5 (neg2 b6) (neg2 b9)

theorem d20449 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u6x0 (d20446 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b548 : v 548 := u8x1 (d20412 v h) b17 (neg2 b86) b19 (neg2 b58) b576 b444 b443
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b5 : ¬ v 5 := u7x0 (d20447 v h) (neg2 b30) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b21 : v 21 := u11x0 (d20448 v h) b5 b193 b19 b29 (neg2 b27) (neg2 b3) (neg2 b58) b444 (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b81 : v 81 := u14x1 (d18595 v h) b35 b29 (neg2 b102) b289 b337 b443 (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b6) b10
  exact u3x3 h.g7.c619 (neg2 b68) (neg2 b81) b33

theorem d20450 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u6x0 (d20446 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : v 17 := u7x0 (d20449 v h) b19 (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b5 : v 5 := u11x3 (d20433 v h) (neg2 b17) b19 b60 (neg2 b3) (neg2 b20) (neg2 b58) b576 b444 b18 b10
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b30 : ¬ v 30 := u7x1 (d20447 v h) (neg2 b5) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b548 : v 548 := u10x1 (d19782 v h) b576 (neg2 b377) b19 b443 b444 b508 (neg2 b86) b21 b507
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  exact u2x2 h.g32.c2759 (neg2 b548) b64

theorem d20451 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 21 ∨ v 301 ∨ v 349 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18760 v h) b301 b303 b349 b507 b508 (neg2 b86) b21 b352 b351 b304

theorem d20452 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u6x0 (d20431 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b29 : ¬ v 29 := u6x0 (d20446 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b19 : v 19 := u6x0 (d20450 v h) (neg2 b3) b576 b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b93 : ¬ v 93 := u14x0 (d20441 v h) (neg2 b78) b219 b21 b17 (neg2 b19) b60 (neg2 b27) (neg2 b20) (neg2 b58) b576 b444 b18 (neg2 b6)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b11 : ¬ v 11 := u4x1 h.g1.c107 (neg2 b9) (neg2 b37) (neg2 b38)
  have b5 : ¬ v 5 := u8x7 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444
  exact u8x8 (d17928 v h) b11 b5 b214 b178 b29 b7 (neg2 b58) b21

theorem d20453 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 576 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u5x0 (d20452 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u5x0 (d20411 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b58 : v 58 := u5x0 (d20348 v h) b576 b444 (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : v 17 := u6x0 (d15831 v h) (neg2 b58) b18 b3 b444 b60
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b508 : v 508 := u6x1 (d15407 v h) b3 (neg2 b58) b60 b10 b33
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u9x1 (d20358 v h) (neg2 b173) b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  exact u5x5 (d18848 v h) b147 b78 b148 b149 b18

theorem d20454 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 2 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  exact u2x2 (d18831 v h) b172 b173

theorem d20455 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 16 ∨ ¬ v 39 ∨ v 197 ∨ ¬ v 33 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  exact u5x5 (d18905 v h) b43 b198 b197 b199 b79

theorem d20456 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b49 : ¬ v 49 := u8x0 (d19164 v h) (neg2 b16) b79 (neg2 b33) (neg2 b39) (neg2 b3) b202 (neg2 b6)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b41 : ¬ v 41 := u8x0 (d20455 v h) (neg2 b16) (neg2 b39) b197 (neg2 b33) (neg2 b3) b79 (neg2 b6)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b179 : v 179 := u5x1 (d18901 v h) b178 b5 b177 b79
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  exact u2x2 h.g10.c929 (neg2 b179) b100

theorem d20457 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 63 ∨ v 21 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  exact u8x8 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)

theorem d20458 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 27 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 3 ∨ v 26 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b7 : ¬ v 7 := u7x0 (d20457 v h) b63 b21 (neg2 b5) (neg2 b58) (neg2 b2) b444
  have b101 : v 101 := u8x0 (d20422 v h) b7 (neg2 b5) b8 b27 b444 b443 (neg2 b6)
  exact u10x10 (d20421 v h) (neg2 b101) b26 b7 (neg2 b5) b8 b27 (neg2 b379) (neg2 b2) (neg2 b6) (neg2 b9)

theorem d20459 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 508 ∨ ¬ v 39 ∨ v 604 ∨ v 24 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ ¬ v 100 ∨ ¬ v 93 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 29 ∨ ¬ v 31 ∨ v 603 ∨ v 444 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u8x0 (d18128 v h) (neg2 b100) b24 b22 b604 b444 b603 b443
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b305 : ¬ v 305 := u5x0 (d18878 v h) b310 b22 b307 (neg2 b93)
  have b89 : ¬ v 89 := u4x1 (d10167 v h) b353 b559 b560
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  have b287 : ¬ v 287 := u5x0 (d18883 v h) b89 b291 b292 b289
  have b335 : ¬ v 335 := u5x0 (d18818 v h) b90 b339 b340 b337
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20461 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 30 ∨ v 608 ∨ v 292 ∨ ¬ v 101 ∨ v 291 ∨ v 289 ∨ v 27 ∨ v 559 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b89 : v 89 := u5x1 (d18883 v h) (neg2 b287) b291 b292 b289
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b353 : v 353 := u4x0 (d10167 v h) (neg2 b89) b559 b560
  exact u3x3 h.g38.c3417 (neg2 b610) (neg2 b353) b30

theorem d20462 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 27 ∨ v 17 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x0 (d20456 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b5 : ¬ v 5 := u9x0 (d20458 v h) b27 (neg2 b58) (neg2 b378) (neg2 b3) b26 b444 (neg2 b6) (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b21 : v 21 := u3x1 (d18796 v h) (neg2 b100) b243
  have b8 : v 8 := u16x8 (d20425 v h) b259 (neg2 b93) b208 (neg2 b101) b26 (neg2 b29) b5 b17 b27 (neg2 b3) (neg2 b20) (neg2 b58) b444 b18 (neg2 b9)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : ¬ v 40 := u3x2 (d18728 v h) (neg2 b16) (neg2 b8)
  have b508 : v 508 := u8x4 (d4989 v h) (neg2 b102) b35 b40 b612 b443 (neg2 b377) b444
  have b30 : ¬ v 30 := u21x0 (d20459 v h) (neg2 b508) (neg2 b39) b604 b24 (neg2 b21) (neg2 b102) b340 b292 b339 b291 (neg2 b100) (neg2 b93) b5 (neg2 b58) (neg2 b29) (neg2 b31) b603 b444 b443 (neg2 b9)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b287 : ¬ v 287 := u10x0 (d20461 v h) b30 b608 b292 (neg2 b101) b291 b289 b27 b559 b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b90 : v 90 := u5x1 (d18818 v h) (neg2 b335) b339 b340 b337
  have b305 : ¬ v 305 := u6x1 (d10267 v h) b30 b610 b608 (neg2 b101) b607
  exact u4x4 (d10175 v h) b305 (neg2 b90) b564 b563

theorem d20463 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 17 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x0 (d20456 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b5 : ¬ v 5 := u9x0 (d20458 v h) b27 (neg2 b58) (neg2 b378) (neg2 b3) b26 b444 (neg2 b6) (neg2 b9)
  have b86 : v 86 := u9x0 (d20462 v h) b27 b17 b19 (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b94 : ¬ v 94 := u12x2 (d18613 v h) (neg2 b29) (neg2 b86) b79 (neg2 b58) b17 b27 b443 b444 b19 b5 (neg2 b9)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b100 : v 100 := u13x0 (d18357 v h) b19 b292 b340 b27 b189 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b21 : v 21 := u3x1 (d18796 v h) (neg2 b100) b243
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b548 : v 548 := u10x1 (d17673 v h) b19 (neg2 b86) b7 b17 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378)
  exact u3x3 h.g32.c2766 (neg2 b548) (neg2 b65) b23

theorem d20464 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 5 ∨ v 61 ∨ ¬ v 58 ∨ ¬ v 3 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b425 : v 425 := u10x0 (d19297 v h) (neg2 b33) b508 b18 (neg2 b3) (neg2 b58) b60 (neg2 b20) b444 b8
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b461 : v 461 := u9x3 (d17333 v h) b61 b453 (neg2 b9) (neg2 b379) (neg2 b376) b18 b21 (neg2 b2)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  exact u3x3 h.g29.c2563 (neg2 b509) (neg2 b287) b35

theorem d20465 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x0 (d20456 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b21 : v 21 := u8x0 (d20464 v h) b5 b61 (neg2 b58) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b172 : ¬ v 172 := u17x6 (d20373 v h) b35 b81 b253 (neg2 b27) (neg2 b29) b79 b59 b19 b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6) b10
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u11x11 (d18589 v h) b95 b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10

theorem d20466 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : ¬ v 69 := u6x0 (d20456 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b27 : ¬ v 27 := u7x0 (d20465 v h) b19 (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u9x0 (d20458 v h) b27 (neg2 b58) (neg2 b378) (neg2 b3) b26 b444 (neg2 b6) (neg2 b9)
  have b17 : v 17 := u8x1 (d20463 v h) b27 b19 (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b21 : v 21 := u8x0 (d20464 v h) b5 b61 (neg2 b58) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u9x9 (d20414 v h) b8 (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10

theorem d20467 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 3 ∨ v 26 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b5 : ¬ v 5 := u9x0 (d20458 v h) b27 (neg2 b58) (neg2 b378) (neg2 b3) b26 b444 (neg2 b6) (neg2 b9)
  exact u8x8 (d20464 v h) b21 b5 b61 (neg2 b58) (neg2 b3) b444 (neg2 b6) (neg2 b9)

theorem d20468 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u6x0 (d20456 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u6x0 (d20466 v h) (neg2 b3) (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b27 : v 27 := u9x0 (d20467 v h) b21 (neg2 b58) (neg2 b378) (neg2 b3) b26 b444 (neg2 b6) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b61 : v 61 := u8x2 (d20464 v h) b21 b5 (neg2 b58) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b425 : v 425 := u10x0 (d19297 v h) (neg2 b33) b508 b18 (neg2 b3) (neg2 b58) b60 (neg2 b20) b444 b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  exact u2x2 h.g30.c2606 (neg2 b522) (neg2 b335)

theorem d20469 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d20470 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 576 ∨ v 60 ∨ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b68 : v 68 := u3x0 (d20469 v h) b3 b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b17 : v 17 := u6x0 (d15831 v h) (neg2 b58) b18 b3 b444 b60
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b508 : v 508 := u6x1 (d15407 v h) b3 (neg2 b58) b60 b10 b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  exact u5x5 (d18848 v h) b147 b78 b148 b149 b18

end Cached8101.AsymSevenEight
