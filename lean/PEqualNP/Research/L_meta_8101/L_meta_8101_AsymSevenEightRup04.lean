import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup03

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d5617 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 136 ∨ v 253 ∨ v 213 ∨ ¬ v 62 ∨ ¬ v 6 ∨ v 7 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d5618 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 253 ∨ v 223 ∨ v 213 ∨ v 208 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : ¬ v 22 := u13x0 (d5617 v h) (neg2 b17) (neg2 b18) (neg2 b136) b253 b213 (neg2 b62) (neg2 b6) b7 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d5619 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 62 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5620 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 258 ∨ v 289 ∨ v 337 ∨ ¬ v 95 ∨ v 21 ∨ v 444 ∨ v 443 ∨ v 256 ∨ ¬ v 18 ∨ ¬ v 207 ∨ v 255 ∨ v 336 ∨ v 288 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b214 : v 214 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : v 257 := u6x3 h.g14.c1236 b21 b255 b256 b258 b259
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b36 : v 36 := u3x2 h.g12.c1040 (neg2 b207) (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5621 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 476 ∨ ¬ v 14 ∨ ¬ v 62 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  exact u4x4 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b28) (neg2 b31)

theorem d5622 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 264 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 262 ∨ ¬ v 136 ∨ v 260 ∨ v 26 ∨ v 29 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b31 : ¬ v 31 := u4x3 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b28)
  have b81 : ¬ v 81 := u6x3 (d5099 v h) (neg2 b136) b26 b25 (neg2 b18) (neg2 b17)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  exact u6x6 h.g14.c1250 b29 b260 b261 b262 b263 b264

theorem d5623 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u9x0 (d5583 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b94 : ¬ v 94 := u9x0 (d5614 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b136 : v 136 := u5x3 (d5568 v h) (neg2 b207) b139 b135 b26
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b253 : v 253 := u16x1 (d5618 v h) (neg2 b136) b223 b213 b208 (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b214 : ¬ v 214 := u18x0 (d5620 v h) b258 b289 b337 (neg2 b95) b21 b444 b443 b256 (neg2 b18) (neg2 b207) b255 b336 b288 b27 (neg2 b6) (neg2 b8) (neg2 b2)
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b28 : ¬ v 28 := u12x0 (d5622 v h) b264 (neg2 b14) (neg2 b17) (neg2 b18) b262 (neg2 b136) b260 b26 b29 (neg2 b8) (neg2 b3)
  have b25 : v 25 := u9x2 (d5543 v h) (neg2 b136) b28 b7 b26 b29 b10 (neg2 b9) (neg2 b2)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b508 : v 508 := u11x1 (d5567 v h) (neg2 b78) b242 b580 b552 b240 b206 b205 b26 b29 b10
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b261 : v 261 := u6x2 h.g14.c1250 b29 b260 b262 b263 b264
  exact u2x2 h.g14.c1239 (neg2 b261) b81

theorem d5624 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 484 ∨ v 6 ∨ v 26 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  exact u5x5 h.g28.c2471 b26 b483 b484 b485 b486

theorem d5625 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 183 ∨ v 184 ∨ v 135 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b181 : v 181 := u6x1 (d5151 v h) b78 b135 b184 b183 b6
  exact u2x2 h.g10.c935 (neg2 b181) b79

theorem d5626 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 63 ∨ v 507 ∨ ¬ v 94 ∨ v 28 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b582 : v 582 := u8x2 (d5530 v h) b63 b507 (neg2 b478) (neg2 b94) b26 b29 b10
  exact u3x3 h.g35.c3118 (neg2 b582) (neg2 b341) b28

theorem d5629 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 63 ∨ ¬ v 94 ∨ v 579 ∨ v 28 ∨ v 476 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b478 : ¬ v 478 := u8x0 (d5626 v h) b63 b507 (neg2 b94) b28 b26 b29 b10
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b428 : v 428 := u5x2 h.g25.c2241 b10 b427 b429 b430
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b60 : v 60 := u2x1 h.g25.c2233 (neg2 b428)
  exact u3x3 h.g35.c3100 (neg2 b580) (neg2 b60) b26

theorem d5630 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 184 ∨ v 194 ∨ v 192 ∨ v 135 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b36 : v 36 := u3x2 h.g29.c2547 (neg2 b507) (neg2 b378)
  have b183 : v 183 := u5x1 (d5625 v h) (neg2 b507) b184 b135 b6
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d5631 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 155 ∨ v 150 ∨ v 444 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 154 ∨ v 158 ∨ ¬ v 102 ∨ v 135 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 6 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b181 : v 181 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b78 : ¬ v 78 := u2x1 h.g10.c936 (neg2 b181)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b444 b6

theorem d5632 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 14 ∨ v 190 ∨ v 155 ∨ v 150 ∨ v 250 ∨ v 444 ∨ v 366 ∨ v 318 ∨ v 67 ∨ v 21 ∨ v 154 ∨ v 194 ∨ v 159 ∨ ¬ v 20 ∨ ¬ v 208 ∨ v 192 ∨ v 242 ∨ ¬ v 173 ∨ v 241 ∨ ¬ v 137 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 7 ∨ v 26 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3850 (neg2 b173) (neg2 b208) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3849 (neg2 b173) (neg2 b208) (neg2 b475)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b371 : ¬ v 371 := u3x1 h.g26.c2292 (neg2 b443) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b611 : ¬ v 611 := u3x0 h.g39.c3430 (neg2 b377) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  exact u14x14 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21

theorem d5633 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 430 ∨ v 414 ∨ v 507 ∨ v 154 ∨ v 159 ∨ v 158 ∨ ¬ v 94 ∨ v 28 ∨ ¬ v 27 ∨ v 62 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b63 : v 63 := u9x1 (d5629 v h) b507 (neg2 b94) b579 b28 b476 b26 b29 b10
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b299 : ¬ v 299 := u8x0 (d5531 v h) (neg2 b63) b582 b430 (neg2 b94) b26 b29 b10
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b293 : ¬ v 293 := u3x1 h.g35.c3110 (neg2 b581) b28
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u7x1 (d5545 v h) b293 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  exact u9x9 (d5471 v h) (neg2 b35) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)

theorem d5634 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 18 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b136 : ¬ v 136 := u7x0 (d5624 v h) b484 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b205 : ¬ v 205 := u2x1 h.g41.c3757 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b96 : ¬ v 96 := u5x0 (d4828 v h) (neg2 b208) (neg2 b5) (neg2 b173) (neg2 b7)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b507 : ¬ v 507 := u9x0 (d5630 v h) b184 b194 b192 b135 (neg2 b378) (neg2 b7) (neg2 b8) (neg2 b5)
  have b63 : v 63 := u9x1 (d5629 v h) b507 (neg2 b94) b579 b28 b476 b26 b29 b10
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b181 : ¬ v 181 := u17x0 (d5631 v h) b155 b150 b444 b339 b291 b19 b154 b158 (neg2 b102) b135 (neg2 b94) (neg2 b27) b6 b26 (neg2 b5) (neg2 b2)
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b475 : ¬ v 475 := u30x0 (d5632 v h) (neg2 b14) b190 b155 b150 b250 b444 b366 b318 b67 b21 b154 b194 b159 (neg2 b20) (neg2 b208) b192 b242 (neg2 b173) b241 (neg2 b137) b153 (neg2 b27) (neg2 b7) b26 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b329 : ¬ v 329 := u9x0 (d5423 v h) b580 b476 (neg2 b14) (neg2 b94) b579 b475 b26 (neg2 b8)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b478 : ¬ v 478 := u18x0 (d5633 v h) b430 b414 b507 b154 b159 b158 (neg2 b94) b28 (neg2 b27) b62 b6 b26 b29 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u9x9 (d5471 v h) (neg2 b35) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)

theorem d5635 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 94 ∨ v 579 ∨ v 28 ∨ v 476 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b507 : v 507 := u9x0 (d5629 v h) b63 (neg2 b94) b579 b28 b476 b26 b29 b10
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  exact u2x2 h.g29.c2540 (neg2 b507) (neg2 b80)

theorem d5636 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 27 ∨ v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b136 : ¬ v 136 := u7x0 (d5624 v h) b484 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b135 : ¬ v 135 := u8x0 (d5635 v h) (neg2 b94) b579 b28 b476 b26 b29 b10
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b18 : v 18 := u12x1 (d5634 v h) b135 (neg2 b94) (neg2 b27) b62 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  exact u3x3 (d4959 v h) (neg2 b173) b209 b20

theorem d5637 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 208 ∨ v 136 ∨ v 6 ∨ v 26 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3757 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5638 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 525 ∨ v 507 ∨ v 411 ∨ v 524 ∨ v 508 ∨ v 412 ∨ v 523 ∨ ¬ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b523 : ¬ v 523 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d5639 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 62 ∨ v 6 ∨ ¬ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b293 : v 293 := u7x0 (d5428 v h) (neg2 b80) b62 b26 b29 (neg2 b9) (neg2 b2)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b478 : ¬ v 478 := u12x0 (d5638 v h) b525 b507 b411 b524 b508 b412 b523 (neg2 b7) b26 b29 (neg2 b2)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d5640 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b136 : ¬ v 136 := u7x0 (d5624 v h) b484 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b135 : ¬ v 135 := u9x0 (d5639 v h) b62 b6 (neg2 b7) b26 b29 b10 (neg2 b9) (neg2 b2)
  have b27 : v 27 := u5x1 (d5382 v h) b135 b29 b136 b6
  have b208 : v 208 := u6x1 (d5637 v h) b135 b136 b6 b26 b29
  have b94 : ¬ v 94 := u10x0 (d5636 v h) (neg2 b27) b62 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d5641 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 580 ∨ ¬ v 94 ∨ v 6 ∨ v 26 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d5642 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 476 ∨ v 192 ∨ v 339 ∨ v 21 ∨ v 17 ∨ v 158 ∨ v 291 ∨ ¬ v 85 ∨ v 580 ∨ v 552 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 190 ∨ v 155 ∨ v 150 ∨ v 336 ∨ v 288 ∨ v 206 ∨ v 205 ∨ v 135 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b78 : ¬ v 78 := u11x0 (d5567 v h) b508 b242 b580 b552 b240 b206 b205 b26 b29 b10
  have b507 : v 507 := u9x0 (d5629 v h) b63 (neg2 b94) b579 b28 b476 b26 b29 b10
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b183 : v 183 := u5x1 (d5625 v h) (neg2 b507) b184 b135 b6
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b444 : v 444 := u12x10 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  exact u3x3 h.g29.c2544 (neg2 b507) (neg2 b371) b33

theorem d5643 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ ¬ v 20 ∨ v 136 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b259 : v 259 := u9x5 (d5008 v h) b136 b255 b135 b34 b256 b18 b21 b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d5644 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 507 ∨ ¬ v 63 ∨ v 508 ∨ v 28 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b299 : ¬ v 299 := u8x0 (d5531 v h) (neg2 b63) b582 b430 (neg2 b94) b26 b29 b10
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5645 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 475 ∨ ¬ v 63 ∨ v 476 ∨ v 508 ∨ v 580 ∨ v 28 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b478 : ¬ v 478 := u9x0 (d5644 v h) b507 (neg2 b63) b508 b28 (neg2 b94) b26 b29 b10
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  have b579 : v 579 := u5x1 h.g35.c3081 (neg2 b94) b580 b581 b582
  have b376 : v 376 := u2x1 h.g25.c2231 (neg2 b427)
  exact u3x3 h.g35.c3091 (neg2 b579) (neg2 b376) b26

theorem d5646 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 508 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 137 ∨ v 580 ∨ v 552 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 190 ∨ v 155 ∨ v 150 ∨ v 250 ∨ v 180 ∨ v 366 ∨ v 336 ∨ v 318 ∨ v 288 ∨ v 206 ∨ v 205 ∨ v 135 ∨ v 67 ∨ ¬ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b78 : ¬ v 78 := u11x0 (d5567 v h) b508 b242 b580 b552 b240 b206 b205 b26 b29 b10
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b96 : ¬ v 96 := u5x0 (d4828 v h) (neg2 b208) (neg2 b5) (neg2 b173) (neg2 b7)
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b63 : v 63 := u29x0 (d5642 v h) b476 b192 b339 b21 b17 b158 b291 (neg2 b85) b580 b552 b28 (neg2 b27) (neg2 b94) b190 b155 b150 b336 b288 b206 b205 b135 b6 b26 b29 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b181 : ¬ v 181 := u17x0 (d5631 v h) b155 b150 b444 b339 b291 b19 b154 b158 (neg2 b102) b135 (neg2 b94) (neg2 b27) b6 b26 (neg2 b5) (neg2 b2)
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b475 : ¬ v 475 := u30x0 (d5632 v h) (neg2 b14) b190 b155 b150 b250 b444 b366 b318 b67 b21 b154 b194 b159 (neg2 b20) (neg2 b208) b192 b242 (neg2 b173) b241 (neg2 b137) b153 (neg2 b27) (neg2 b7) b26 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b507 : v 507 := u11x0 (d5645 v h) b475 (neg2 b63) b476 b508 b580 b28 (neg2 b94) b26 b29 b10
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b444 b6

theorem d5647 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u8x0 (d5640 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b136 : ¬ v 136 := u8x0 (d5641 v h) b580 (neg2 b94) b6 b26 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b208 : v 208 := u6x1 (d5637 v h) b135 b136 b6 b26 b29
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b508 : ¬ v 508 := u10x0 (d5643 v h) b21 (neg2 b20) b136 (neg2 b62) (neg2 b7) b10 (neg2 b8) (neg2 b5) (neg2 b2)
  have b78 : ¬ v 78 := u11x0 (d5567 v h) b508 b242 b580 b552 b240 b206 b205 b26 b29 b10
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b476 : v 476 := u32x0 (d5646 v h) b508 b21 (neg2 b20) (neg2 b173) (neg2 b208) (neg2 b137) b580 b552 (neg2 b27) (neg2 b94) b190 b155 b150 b250 b180 b366 b336 b318 b288 b206 b205 b135 b67 (neg2 b7) b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b445 : ¬ v 445 := u4x2 h.g41.c3851 (neg2 b173) (neg2 b208) (neg2 b476)
  have b446 : ¬ v 446 := u4x2 h.g41.c3852 (neg2 b173) (neg2 b208) (neg2 b476)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b374 : ¬ v 374 := u18x0 (d5501 v h) (neg2 b371) b192 b543 b576 b512 b446 b445 b35 b11 b17 (neg2 b93) (neg2 b85) b194 b190 b6 b10 (neg2 b3)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b372 : ¬ v 372 := u3x0 h.g23.c2045 (neg2 b381) b13
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  exact u3x3 h.g35.c3070 (neg2 b577) (neg2 b299) b21

theorem d5648 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u8x0 (d5640 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b27 : ¬ v 27 := u9x0 (d5647 v h) (neg2 b94) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : v 136 := u5x3 (d5382 v h) b135 b27 b29 b6
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b580 : v 580 := u8x1 (d5641 v h) (neg2 b136) (neg2 b94) b6 b26 b10 (neg2 b9) (neg2 b5)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b63 : ¬ v 63 := u3x1 h.g35.c3103 (neg2 b580) b29
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d5649 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b7 : v 7 := u8x0 (d5623 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u8x0 (d5640 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b94 : ¬ v 94 := u8x0 (d5648 v h) b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b136 : v 136 := u6x2 (d5637 v h) b135 b208 b6 b26 b29
  have b173 : ¬ v 173 := u4x0 (d4161 v h) b209 b208 b205
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  exact u8x8 (d5407 v h) (neg2 b329) (neg2 b62) (neg2 b207) (neg2 b172) b477 b553 b26 (neg2 b78)

theorem d5650 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 62 ∨ v 7 ∨ v 27 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  exact u2x2 h.g28.c2476 (neg2 b489) b293

theorem d5651 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 6 ∨ v 7 ∨ v 27 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b136 : ¬ v 136 := u7x0 (d5650 v h) b62 b7 b27 b29 (neg2 b9) (neg2 b5)
  have b135 : v 135 := u5x0 (d5382 v h) b27 b29 b136 b6
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  exact u2x2 h.g28.c2476 (neg2 b489) b293

theorem d5652 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 476 ∨ v 39 ∨ v 532 ∨ v 31 ∨ v 531 ∨ v 475 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b532 : ¬ v 532 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b531 : ¬ v 531 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b533 : ¬ v 533 := u2x0 h.g30.c2636 (neg2 b311)
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b534 : v 534 := u5x4 h.g30.c2641 b39 b531 b532 b533
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  exact u3x3 h.g28.c2446 (neg2 b478) (neg2 b347) b29

theorem d5653 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 40 ∨ v 39 ∨ v 35 ∨ ¬ v 102 ∨ ¬ v 78 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b444 : v 444 := u7x1 (d5237 v h) (neg2 b65) b39 (neg2 b102) (neg2 b78) b35 b40
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d5654 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 580 ∨ v 39 ∨ v 532 ∨ v 31 ∨ v 531 ∨ v 579 ∨ v 475 ∨ ¬ v 94 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b532 : ¬ v 532 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b531 : ¬ v 531 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b359 : ¬ v 359 := u8x0 (d5120 v h) b31 b29 b39 b475 b531 b532 b476
  have b311 : ¬ v 311 := u8x0 (d5652 v h) b476 b39 b532 b31 b531 b475 b29
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b581 : ¬ v 581 := u2x0 h.g35.c3106 b311
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d5655 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 261 ∨ ¬ v 13 ∨ ¬ v 102 ∨ v 518 ∨ v 454 ∨ v 517 ∨ v 453 ∨ v 289 ∨ v 337 ∨ ¬ v 78 ∨ ¬ v 172 ∨ v 260 ∨ v 336 ∨ v 288 ∨ ¬ v 94 ∨ ¬ v 26 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b40 : ¬ v 40 := u4x3 h.g5.c433 (neg2 b26) (neg2 b32) (neg2 b34)
  have b580 : ¬ v 580 := u7x0 (d5653 v h) b40 b39 b35 (neg2 b102) (neg2 b78) b27
  have b476 : v 476 := u10x0 (d5654 v h) b580 b39 b532 b31 b531 b579 b475 (neg2 b94) b29
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d5656 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 63 ∨ v 547 ∨ ¬ v 86 ∨ ¬ v 329 ∨ ¬ v 281 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b549 : ¬ v 549 := u3x0 h.g32.c2770 (neg2 b281) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  exact u5x5 h.g31.c2743 (neg2 b86) b547 b548 b549 b550

theorem d5657 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 444 ∨ v 443 ∨ ¬ v 329 ∨ ¬ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b446 : ¬ v 446 := u3x0 h.g26.c2318 (neg2 b329) b18
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5658 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b62 : v 62 := u7x0 (d5651 v h) b6 b7 b27 b29 (neg2 b9) (neg2 b5)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : v 136 := u5x3 (d5382 v h) b135 b27 b29 b6
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b555 : ¬ v 555 := u2x0 h.g32.c2828 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b213 : v 213 := u6x4 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b81 : ¬ v 81 := u9x3 (d5332 v h) b227 (neg2 b75) b229 (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b63 : v 63 := u20x0 (d5655 v h) b261 (neg2 b13) (neg2 b102) b518 b454 b517 b453 b289 b337 (neg2 b78) (neg2 b172) b260 b336 b288 (neg2 b94) (neg2 b26) b29 (neg2 b5) (neg2 b2)
  have b444 : ¬ v 444 := u9x0 (d5656 v h) (neg2 b63) b547 (neg2 b86) (neg2 b329) (neg2 b281) (neg2 b9) (neg2 b5) (neg2 b2)
  have b18 : v 18 := u5x0 (d5657 v h) b444 b443 (neg2 b329) (neg2 b281)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b262 : v 262 := u6x3 h.g14.c1250 b29 b260 b261 b263 b264
  have b88 : v 88 := u2x1 h.g14.c1241 (neg2 b262)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b558 : ¬ v 558 := u3x0 h.g33.c2860 (neg2 b329) b34
  have b557 : ¬ v 557 := u3x0 h.g33.c2852 (neg2 b281) b34
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  exact u5x5 h.g32.c2825 (neg2 b88) b555 b556 b557 b558

theorem d5659 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 476 ∨ v 508 ∨ ¬ v 62 ∨ ¬ v 136 ∨ v 170 ∨ ¬ v 6 ∨ ¬ v 94 ∨ v 7 ∨ ¬ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : v 213 := u6x4 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5660 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 227 ∨ ¬ v 13 ∨ v 226 ∨ v 229 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  exact u2x2 h.g12.c1108 (neg2 b228) b39

theorem d5661 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 13 ∨ v 226 ∨ ¬ v 28 ∨ v 229 ∨ v 260 ∨ v 250 ∨ ¬ v 75 ∨ ¬ v 136 ∨ ¬ v 6 ∨ v 263 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b81 : ¬ v 81 := u9x3 (d5332 v h) b227 (neg2 b75) b229 (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b28) (neg2 b32)

theorem d5662 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 444 ∨ v 476 ∨ v 508 ∨ v 67 ∨ v 507 ∨ v 475 ∨ v 443 ∨ v 135 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b478 : ¬ v 478 := u8x0 (d5615 v h) b20 b21 b444 b507 b443 b508 b29
  have b477 : ¬ v 477 := u8x0 (d5616 v h) b20 b21 b444 b507 b443 b508 b29
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5663 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 13 ∨ ¬ v 172 ∨ v 229 ∨ ¬ v 62 ∨ ¬ v 136 ∨ ¬ v 6 ∨ v 263 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  exact u18x18 (d5661 v h) (neg2 b172) (neg2 b13) b226 (neg2 b28) b229 b260 b250 (neg2 b75) (neg2 b136) (neg2 b6) b263 b27 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5664 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 508 ∨ ¬ v 136 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b62 : v 62 := u7x1 (d5650 v h) (neg2 b136) b7 b27 b29 (neg2 b9) (neg2 b5)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b61 : ¬ v 61 := u14x0 (d5659 v h) b476 b508 (neg2 b62) (neg2 b136) b170 (neg2 b6) (neg2 b94) b7 (neg2 b26) b29 b10 (neg2 b5) (neg2 b2)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b171 : ¬ v 171 := u14x0 (d5662 v h) b444 b476 b508 b67 b507 b475 b443 b135 b29 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : v 213 := u6x4 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b580 : ¬ v 580 := u15x0 (d5663 v h) (neg2 b13) (neg2 b172) b229 (neg2 b62) (neg2 b136) (neg2 b6) b263 b27 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5665 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 476 ∨ v 508 ∨ ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5666 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 136 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b62 : v 62 := u7x1 (d5650 v h) (neg2 b136) b7 b27 b29 (neg2 b9) (neg2 b5)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b476 : v 476 := u12x0 (d5664 v h) b508 (neg2 b136) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b13 : ¬ v 13 := u11x0 (d5665 v h) (neg2 b476) b508 (neg2 b78) (neg2 b6) (neg2 b94) (neg2 b26) b29 b10 (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b554 : ¬ v 554 := u3x0 h.g32.c2823 (neg2 b359) b31
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  exact u2x2 h.g32.c2809 (neg2 b553) b305

theorem d5667 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 253 ∨ v 328 ∨ v 280 ∨ v 35 ∨ v 261 ∨ v 476 ∨ v 580 ∨ v 552 ∨ v 325 ∨ v 277 ∨ v 260 ∨ v 250 ∨ v 455 ∨ v 391 ∨ v 209 ∨ v 456 ∨ v 324 ∨ v 276 ∨ v 206 ∨ v 392 ∨ v 373 ∨ v 579 ∨ v 551 ∨ v 475 ∨ v 372 ∨ v 251 ∨ v 205 ∨ ¬ v 94 ∨ v 7 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b455 : ¬ v 455 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b25 : ¬ v 25 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b32)
  have b28 : ¬ v 28 := u4x2 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b32)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b293 : ¬ v 293 := u13x0 (d5540 v h) b580 b552 b209 b391 b206 b392 b579 b551 b205 b28 b25 b7
  have b17 : v 17 := u12x0 (d5232 v h) b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  exact u3x3 h.g35.c3109 (neg2 b581) (neg2 b287) b27

theorem d5668 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 444 ∨ v 328 ∨ v 280 ∨ v 340 ∨ v 292 ∨ v 35 ∨ v 261 ∨ v 476 ∨ v 580 ∨ v 552 ∨ v 224 ∨ v 325 ∨ v 277 ∨ v 260 ∨ v 220 ∨ v 250 ∨ v 455 ∨ v 391 ∨ v 209 ∨ v 456 ∨ v 336 ∨ v 324 ∨ v 288 ∨ v 276 ∨ v 206 ∨ v 67 ∨ v 392 ∨ v 373 ∨ v 579 ∨ v 551 ∨ v 475 ∨ v 443 ∨ v 372 ∨ v 251 ∨ v 205 ∨ v 135 ∨ ¬ v 6 ∨ ¬ v 94 ∨ v 7 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b455 : ¬ v 455 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b172 : ¬ v 172 := u35x0 (d5667 v h) b253 b328 b280 b35 b261 b476 b580 b552 b325 b277 b260 b250 b455 b391 b209 b456 b324 b276 b206 b392 b373 b579 b551 b475 b372 b251 b205 (neg2 b94) b7 b27 b29 b10 (neg2 b8) (neg2 b3)
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5669 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b62 : v 62 := u7x1 (d5650 v h) (neg2 b136) b7 b27 b29 (neg2 b9) (neg2 b5)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b456 : ¬ v 456 := u2x0 h.g26.c2349 (neg2 b62)
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b508 : v 508 := u11x0 (d5666 v h) (neg2 b136) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b476 : ¬ v 476 := u3x0 h.g27.c2430 (neg2 b63) b29
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b13 : ¬ v 13 := u47x0 (d5668 v h) b444 b328 b280 b340 b292 b35 b261 b476 b580 b552 b224 b325 b277 b260 b220 b250 b455 b391 b209 b456 b336 b324 b288 b276 b206 b67 b392 b373 b579 b551 b475 b443 b372 b251 b205 b135 (neg2 b6) (neg2 b94) b7 b27 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5670 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 580 ∨ ¬ v 13 ∨ ¬ v 379 ∨ v 62 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b136 : ¬ v 136 := u10x0 (d5669 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 (d4710 v h) (neg2 b172) b17
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b275 : ¬ v 275 := u14x1 (d5586 v h) b23 (neg2 b86) b222 (neg2 b65) b448 b224 b447 b221 b547 b220 (neg2 b6) (neg2 b8) (neg2 b3)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d5671 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 136 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d5672 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 580 ∨ v 31 ∨ v 14 ∨ ¬ v 13 ∨ v 63 ∨ v 476 ∨ ¬ v 94 ∨ v 29 ∨ v 10 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b39 : v 39 := u10x2 (d5654 v h) b476 b580 b532 b31 b531 b579 b475 (neg2 b94) b29
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  exact u3x3 h.g28.c2438 (neg2 b477) (neg2 b299) b29

theorem d5673 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 507 ∨ v 31 ∨ v 63 ∨ v 476 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b299 : ¬ v 299 := u3x1 h.g35.c3111 (neg2 b581) b29
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  exact u2x2 h.g29.c2568 (neg2 b510) b347

theorem d5674 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 580 ∨ v 31 ∨ v 63 ∨ v 476 ∨ ¬ v 94 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b581 : ¬ v 581 := u6x0 (d5673 v h) b507 b31 b63 b476 b29
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5675 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 63 ∨ v 62 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b136 : ¬ v 136 := u10x0 (d5669 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b580 : ¬ v 580 := u14x1 (d5670 v h) b171 (neg2 b13) (neg2 b379) b62 b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b78 : ¬ v 78 := u11x0 (d5672 v h) b580 b31 b14 (neg2 b13) b63 b476 (neg2 b94) b29 b10 (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b507 : v 507 := u7x0 (d5674 v h) b580 b31 b63 b476 (neg2 b94) b29
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b376 : v 376 := u9x0 (d5574 v h) b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  exact u15x15 (d4986 v h) (neg2 b244) b313 b361 b360 b312 b211 b39 b580 b210 b314 b362 b579 b29 b212 b7

theorem d5676 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 213 ∨ v 214 ∨ v 212 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d5678 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 28 ∨ v 507 ∨ v 63 ∨ v 476 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b299 : ¬ v 299 := u3x1 h.g35.c3111 (neg2 b581) b29
  have b293 : ¬ v 293 := u3x1 h.g35.c3110 (neg2 b581) b28
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g28.c2446 (neg2 b478) (neg2 b347) b29

theorem d5680 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 14 ∨ v 507 ∨ v 63 ∨ ¬ v 85 ∨ v 4 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b299 : ¬ v 299 := u3x1 h.g35.c3111 (neg2 b581) b29
  have b412 : v 412 := u8x1 (d5611 v h) (neg2 b581) b508 b507 b14 b411 b29 b10
  have b545 : ¬ v 545 := u3x0 h.g31.c2733 (neg2 b311) b14
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  exact u3x3 h.g31.c2740 (neg2 b546) (neg2 b347) b10

theorem d5681 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 507 ∨ v 580 ∨ v 63 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 94 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b581 : ¬ v 581 := u8x0 (d5680 v h) b14 b507 b63 (neg2 b85) b4 b29 b10
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b545 : ¬ v 545 := u3x0 h.g31.c2732 (neg2 b299) b10
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  exact u2x2 h.g24.c2173 (neg2 b412) b60

theorem d5682 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 580 ∨ v 63 ∨ v 476 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 94 ∨ v 29 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b31 : v 31 := u7x2 (d5674 v h) b507 b580 b63 b476 (neg2 b94) b29
  have b14 : v 14 := u9x0 (d5681 v h) b507 b580 b63 (neg2 b85) b4 (neg2 b94) b29 b10
  have b28 : ¬ v 28 := u4x2 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b31)
  have b581 : ¬ v 581 := u6x0 (d5678 v h) b28 b507 b63 b476 b29
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b341 : ¬ v 341 := u3x1 h.g35.c3118 (neg2 b582) b28
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g28.c2438 (neg2 b477) (neg2 b299) b29

theorem d5683 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 62 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b136 : ¬ v 136 := u10x0 (d5669 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u12x0 (d5675 v h) b63 b62 b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b580 : ¬ v 580 := u5x0 (d5676 v h) b213 b214 b212 b7
  have b507 : v 507 := u10x0 (d5682 v h) b580 b63 b476 (neg2 b85) b4 (neg2 b94) b29 b10 (neg2 b8)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d5684 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 579 ∨ v 507 ∨ v 23 ∨ v 14 ∨ v 411 ∨ v 548 ∨ v 412 ∨ v 580 ∨ v 460 ∨ v 19 ∨ v 21 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 27 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u8x0 (d4169 v h) b460 b548 b19 (neg2 b86) b550 b21 b462
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5685 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d5686 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 258 ∨ ¬ v 63 ∨ v 262 ∨ v 21 ∨ ¬ v 18 ∨ v 257 ∨ v 263 ∨ ¬ v 26 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d5687 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 411 ∨ ¬ v 63 ∨ v 262 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b81 : v 81 := u10x0 (d5686 v h) b258 (neg2 b63) b262 b21 (neg2 b18) b257 b263 (neg2 b26) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b579 : ¬ v 579 := u2x0 h.g35.c3087 (neg2 b81)
  have b507 : v 507 := u17x2 (d5684 v h) b508 b579 b23 b14 b411 b548 b412 b580 b460 b19 b21 (neg2 b86) (neg2 b94) b27 b29 b10
  exact u2x2 h.g29.c2541 (neg2 b507) (neg2 b81)

theorem d5688 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 20 ∨ v 507 ∨ v 475 ∨ v 443 ∨ v 444 ∨ v 476 ∨ v 21 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b478 : ¬ v 478 := u8x0 (d5615 v h) b20 b21 b444 b507 b443 b508 b29
  have b477 : ¬ v 477 := u8x0 (d5616 v h) b20 b21 b444 b507 b443 b508 b29
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5689 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b136 : ¬ v 136 := u10x0 (d5669 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b63 : v 63 := u11x0 (d5683 v h) b62 b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u14x0 (d5687 v h) b411 (neg2 b63) b262 b21 (neg2 b18) (neg2 b86) (neg2 b6) (neg2 b94) (neg2 b26) b29 b10 (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b508 : v 508 := u9x0 (d5688 v h) b20 b507 b475 b443 b444 b476 b21 b29
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b258 : v 258 := u10x1 (d5686 v h) b81 (neg2 b63) b262 b21 (neg2 b18) b257 b263 (neg2 b26) b29
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b373 : v 373 := u5x0 (d4869 v h) b25 b31 (neg2 b94) (neg2 b80)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d5690 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 62 ∨ ¬ v 18 ∨ v 224 ∨ v 214 ∨ v 212 ∨ v 222 ∨ v 7 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b213 : v 213 := u5x1 (d5676 v h) (neg2 b580) b214 b212 b7
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b20 : ¬ v 20 := u4x1 h.g3.c317 (neg2 b18) (neg2 b26) (neg2 b28)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d5691 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 63 ∨ v 580 ∨ ¬ v 62 ∨ v 224 ∨ ¬ v 137 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 94 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b507 : v 507 := u9x1 (d5681 v h) b14 b580 b63 (neg2 b85) b4 (neg2 b94) b29 b10
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  exact u9x9 (d5606 v h) (neg2 b507) b223 b224 (neg2 b86) b222 (neg2 b137) (neg2 b62) (neg2 b8) (neg2 b3)

theorem d5692 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 580 ∨ ¬ v 62 ∨ v 224 ∨ v 214 ∨ v 212 ∨ ¬ v 137 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b13 : ¬ v 13 := u15x0 (d5691 v h) b63 b580 (neg2 b62) b224 (neg2 b137) (neg2 b86) (neg2 b6) (neg2 b94) b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  exact u10x10 (d5682 v h) b507 b580 b63 b476 (neg2 b85) b4 (neg2 b94) b29 b10 (neg2 b8)

theorem d5693 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b136 : ¬ v 136 := u10x0 (d5669 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b62 : v 62 := u10x0 (d5689 v h) b135 (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b580 : ¬ v 580 := u10x0 (d5690 v h) (neg2 b62) (neg2 b18) b224 b214 b212 b222 b7 (neg2 b26) (neg2 b2)
  have b63 : v 63 := u17x0 (d5692 v h) b580 (neg2 b62) b224 b214 b212 (neg2 b137) (neg2 b86) (neg2 b6) (neg2 b94) b7 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b476 : ¬ v 476 := u3x0 h.g27.c2430 (neg2 b63) b29
  have b13 : ¬ v 13 := u14x0 (d5687 v h) b411 (neg2 b63) b262 b21 (neg2 b18) (neg2 b86) (neg2 b6) (neg2 b94) (neg2 b26) b29 b10 (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b341 : ¬ v 341 := u8x1 (d5608 v h) (neg2 b211) (neg2 b137) b540 b392 b67 b1 b7
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b547 : ¬ v 547 := u2x0 h.g31.c2748 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b549 : ¬ v 549 := u3x0 h.g32.c2772 (neg2 b293) b20
  exact u8x8 (d5598 v h) b20 b549 b547 b443 b445 b19 (neg2 b86) (neg2 b62)

theorem d5694 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : v 6 := u9x0 (d5658 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b135 : v 135 := u9x0 (d5693 v h) (neg2 b94) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b595 : ¬ v 595 := u3x0 h.g37.c3264 (neg2 b371) b1
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  exact u5x5 h.g28.c2482 b27 b487 b488 b489 b490

theorem d5695 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 135 ∨ v 208 ∨ v 27 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b138 : ¬ v 138 := u5x0 (d5581 v h) b207 b208 b240 b29
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b205 : ¬ v 205 := u2x1 h.g41.c3757 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5698 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 289 ∨ v 337 ∨ v 21 ∨ v 444 ∨ v 256 ∨ v 221 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 207 ∨ v 242 ∨ ¬ v 62 ∨ ¬ v 136 ∨ v 240 ∨ v 223 ∨ v 213 ∨ v 7 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b214 : v 214 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b244 : ¬ v 244 := u3x0 h.g13.c1192 (neg2 b101) b29
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b258 : v 258 := u18x1 (d5620 v h) (neg2 b214) b289 b337 (neg2 b95) b21 b444 b443 b256 (neg2 b18) (neg2 b207) b255 b336 b288 b27 (neg2 b6) (neg2 b8) (neg2 b2)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b253 : v 253 := u13x4 (d5617 v h) (neg2 b22) (neg2 b17) (neg2 b18) (neg2 b136) b213 (neg2 b62) (neg2 b6) b7 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d5699 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 313 ∨ v 361 ∨ ¬ v 476 ∨ ¬ v 95 ∨ ¬ v 101 ∨ ¬ v 87 ∨ v 360 ∨ v 312 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b314 : ¬ v 314 := u3x0 h.g18.c1587 (neg2 b87) b31
  have b362 : ¬ v 362 := u3x0 h.g22.c1959 (neg2 b87) b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  exact u5x5 h.g35.c3122 (neg2 b95) b583 b584 b585 b586

theorem d5700 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 552 ∨ v 551 ∨ v 411 ∨ v 12 ∨ ¬ v 87 ∨ v 412 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b553 : ¬ v 553 := u3x0 h.g32.c2814 (neg2 b299) b29
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  exact u2x2 h.g32.c2817 (neg2 b554) b353

theorem d5701 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 12 ∨ v 30 ∨ ¬ v 171 ∨ ¬ v 87 ∨ v 67 ∨ v 507 ∨ v 443 ∨ v 412 ∨ v 135 ∨ v 27 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b551 : ¬ v 551 := u3x0 h.g32.c2797 (neg2 b379) b29
  have b476 : v 476 := u14x2 (d5662 v h) (neg2 b171) b444 b508 b67 b507 b475 b443 b135 b29 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b299 : ¬ v 299 := u9x0 (d5700 v h) b552 b551 b411 b12 (neg2 b87) b412 b29 b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b554 : ¬ v 554 := u3x0 h.g32.c2822 (neg2 b347) b29
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u3x3 h.g32.c2812 (neg2 b553) (neg2 b287) b27

theorem d5702 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u8x0 (d5694 v h) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b136 : v 136 := u5x0 (d5695 v h) b135 b208 b27 b29
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b62 : v 62 := u7x1 (d5650 v h) (neg2 b136) b7 b27 b29 (neg2 b9) (neg2 b5)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b209 : ¬ v 209 := u3x0 (d5619 v h) (neg2 b62) b29
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b6 : v 6 := u3x2 h.g10.c893 (neg2 b171) (neg2 b78)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b214 : ¬ v 214 := u25x0 (d5698 v h) b289 b337 b21 b444 b256 b221 (neg2 b18) (neg2 b17) (neg2 b6) (neg2 b207) b242 (neg2 b62) (neg2 b136) b240 b223 b213 b7 b27 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b244 : ¬ v 244 := u3x0 h.g13.c1192 (neg2 b101) b29
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b63 : v 63 := u17x0 (d5701 v h) b12 b30 (neg2 b171) (neg2 b87) b67 b507 b443 b412 b135 b27 b29 b10 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b476 : ¬ v 476 := u3x0 h.g27.c2430 (neg2 b63) b29
  have b508 : v 508 := u14x3 (d5662 v h) (neg2 b171) b444 b476 b67 b507 b475 b443 b135 b29 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5703 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b135 : v 135 := u8x0 (d5702 v h) b7 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b6 : v 6 := u7x1 (d5651 v h) b62 b7 b27 b29 (neg2 b9) (neg2 b5)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  exact u5x5 h.g28.c2482 b27 b487 b488 b489 b490

theorem d5705 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 443 ∨ ¬ v 329 ∨ ¬ v 281 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b18 : v 18 := u5x0 (d5657 v h) b444 b443 (neg2 b329) (neg2 b281)
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d5706 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 515 ∨ v 289 ∨ v 337 ∨ v 579 ∨ v 507 ∨ v 475 ∨ v 443 ∨ ¬ v 329 ∨ ¬ v 281 ∨ ¬ v 7 ∨ ¬ v 26 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b515 : ¬ v 515 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b581 : ¬ v 581 := u6x0 (d5678 v h) b28 b507 b63 b476 b29
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b580 : ¬ v 580 := u14x0 (d5705 v h) b340 b292 b339 b291 (neg2 b86) b289 b337 b443 (neg2 b329) (neg2 b281) b27 (neg2 b5) (neg2 b2)
  have b31 : v 31 := u7x2 (d5674 v h) b507 b580 b63 b476 (neg2 b94) b29
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b341 : ¬ v 341 := u3x1 h.g35.c3118 (neg2 b582) b28
  have b510 : ¬ v 510 := u3x0 h.g29.c2574 (neg2 b359) b39
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d5708 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 444 ∨ v 336 ∨ v 288 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d5709 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ ¬ v 172 ∨ v 289 ∨ v 337 ∨ ¬ v 329 ∨ ¬ v 281 ∨ ¬ v 136 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b444 : ¬ v 444 := u9x0 (d5656 v h) (neg2 b63) b547 (neg2 b86) (neg2 b329) (neg2 b281) (neg2 b9) (neg2 b5) (neg2 b2)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b18 : v 18 := u5x0 (d5657 v h) b444 b443 (neg2 b329) (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b585 : ¬ v 585 := u3x0 h.g36.c3149 (neg2 b281) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  exact u8x8 (d4152 v h) b37 b585 b613 b614 b586 (neg2 b63) (neg2 b58) (neg2 b172)

theorem d5710 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : v 136 := u5x3 (d5382 v h) b135 b27 b29 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b63 : ¬ v 63 := u13x0 (d5709 v h) (neg2 b102) b339 b291 (neg2 b172) b289 b337 (neg2 b329) (neg2 b281) (neg2 b136) (neg2 b9) (neg2 b5) (neg2 b2)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b476 : v 476 := u19x1 (d5706 v h) b63 (neg2 b102) (neg2 b94) (neg2 b86) b515 b289 b337 b579 b507 b475 b443 (neg2 b329) (neg2 b281) (neg2 b7) (neg2 b26) b29 (neg2 b5) (neg2 b2)
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b19 : v 19 := u12x1 (d5708 v h) b35 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b18 : v 18 := u5x0 (d5657 v h) b444 b443 (neg2 b329) (neg2 b281)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d5713 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 94 ∨ v 579 ∨ v 475 ∨ v 580 ∨ v 476 ∨ v 63 ∨ v 28 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b581 : ¬ v 581 := u6x0 (d5678 v h) b28 b507 b63 b476 b29
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b341 : ¬ v 341 := u3x1 h.g35.c3118 (neg2 b582) b28
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g28.c2438 (neg2 b477) (neg2 b299) b29

theorem d5714 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 378 ∨ ¬ v 376 ∨ ¬ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u3x2 h.g29.c2547 (neg2 b507) (neg2 b378)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d5716 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ v 208 ∨ v 170 ∨ v 27 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5717 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 242 ∨ v 206 ∨ v 205 ∨ v 208 ∨ v 240 ∨ v 27 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5718 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 171 ∨ ¬ v 135 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 h.g40.c3565 (neg2 b135)
  have b71 : ¬ v 71 := u2x0 h.g40.c3574 (neg2 b135)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  exact u7x7 (d5072 v h) (neg2 b26) (neg2 b171) (neg2 b33) (neg2 b34) (neg2 b67) (neg2 b5) (neg2 b2)

theorem d5719 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 427 ∨ v 419 ∨ v 428 ∨ v 420 ∨ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inl z))
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b420 : ¬ v 420 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51) (neg2 b53)

theorem d5720 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 427 ∨ v 419 ∨ v 428 ∨ v 420 ∨ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inl z))
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b420 : ¬ v 420 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43) (neg2 b45)

theorem d5721 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : v 26 := u7x0 (d5649 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : v 7 := u7x0 (d5703 v h) b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b135 : v 135 := u9x0 (d5710 v h) b6 (neg2 b7) (neg2 b26) b29 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b507 : ¬ v 507 := u5x0 (d5714 v h) (neg2 b378) (neg2 b376) (neg2 b7) (neg2 b2)
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b171 : v 171 := u5x0 (d5716 v h) b208 b170 b27 b29
  have b75 : ¬ v 75 := u6x0 (d5718 v h) (neg2 b171) (neg2 b135) (neg2 b26) (neg2 b5) (neg2 b2)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  exact u2x2 h.g30.c2595 (neg2 b518) (neg2 b329)

theorem d5722 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 135 ∨ v 516 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b516 : ¬ v 516 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b580 : v 580 := u8x1 (d5641 v h) (neg2 b136) (neg2 b94) b6 b26 b10 (neg2 b9) (neg2 b5)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b14 : ¬ v 14 := u5x2 (d5621 v h) (neg2 b580) (neg2 b476) (neg2 b62) (neg2 b8)
  have b102 : ¬ v 102 := u12x5 (d5708 v h) b35 b19 b444 b336 b288 b339 b291 (neg2 b86) b289 b337 b443
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u6x6 h.g14.c1222 b10 b250 b251 b252 b253 b254

theorem d5724 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 62 ∨ v 135 ∨ v 411 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b341 : v 341 := u7x1 (d5448 v h) (neg2 b78) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b293 : v 293 := u7x1 (d5451 v h) (neg2 b78) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b1 : v 1 := u7x4 (d5432 v h) (neg2 b341) (neg2 b293) (neg2 b378) b136 b6 b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b18 : v 18 := u13x5 (d5153 v h) b136 b286 b334 b330 b282 b283 b331 b412 b411 b135 b4 b6
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d5725 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 429 ∨ v 18 ∨ v 166 ∨ v 151 ∨ v 169 ∨ v 154 ∨ v 168 ∨ v 153 ∨ v 427 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g6.c499 (neg2 b29) (neg2 b30) (neg2 b53)
  have b167 : v 167 := u6x3 h.g10.c864 b50 b165 b166 b168 b169
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d5726 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 443 ∨ v 444 ∨ v 18 ∨ v 475 ∨ v 476 ∨ v 26 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b446 : ¬ v 446 := u3x0 h.g26.c2318 (neg2 b329) b18
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5727 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 444 ∨ v 336 ∨ v 288 ∨ v 292 ∨ v 340 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d5728 (v : Nat → Prop) (h : Inputs v) : v 291 ∨ v 451 ∨ v 337 ∨ v 289 ∨ v 452 ∨ v 443 ∨ v 444 ∨ v 18 ∨ v 336 ∨ v 288 ∨ v 292 ∨ v 340 ∨ ¬ v 85 ∨ ¬ v 173 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b291 : ¬ v 291 := fun z => rejected (Or.inl z)
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b290 : ¬ v 290 := u3x0 h.g16.c1404 (neg2 b85) b6
  have b339 : v 339 := u12x4 (d5052 v h) (neg2 b85) b292 b340 b291 b289 b337 b443 b336 b288 b444 b6
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  exact u2x2 h.g26.c2344 (neg2 b454) b50

theorem d5729 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 22 ∨ v 160 ∨ v 161 ∨ v 164 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43)
  have b162 : v 162 := u6x3 h.g9.c850 b42 b160 b161 b163 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d5730 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 289 ∨ v 487 ∨ v 443 ∨ v 444 ∨ v 288 ∨ v 290 ∨ ¬ v 173 ∨ v 488 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b335 : ¬ v 335 := u2x1 h.g28.c2480 (neg2 b490)
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5731 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 30 ∨ v 165 ∨ v 166 ∨ v 169 ∨ v 168 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g6.c499 (neg2 b29) (neg2 b30) (neg2 b53)
  have b167 : v 167 := u6x3 h.g10.c864 b50 b165 b166 b168 b169
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d5732 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 18 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 146 ∨ v 169 ∨ v 164 ∨ v 149 ∨ v 154 ∨ v 168 ∨ v 163 ∨ v 153 ∨ v 148 ∨ v 459 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b459 : ¬ v 459 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b61 : ¬ v 61 := u3x1 h.g24.c2176 (neg2 b412) b6
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b53 : ¬ v 53 := u9x0 (d5731 v h) (neg2 b30) b165 b166 b169 b168 (neg2 b29) (neg2 b9) (neg2 b2)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b162 : v 162 := u6x3 h.g9.c850 b42 b160 b161 b163 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d5733 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 412 ∨ v 18 ∨ v 166 ∨ v 151 ∨ v 169 ∨ ¬ v 101 ∨ v 168 ∨ v 153 ∨ ¬ v 378 ∨ v 475 ∨ v 476 ∨ ¬ v 379 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b444 : ¬ v 444 := u14x0 (d5725 v h) b429 b18 b166 b151 b169 b154 b168 b153 b427 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b443 : v 443 := u8x1 (d5726 v h) (neg2 b329) b444 b18 b475 b476 b26 b27
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b20 : v 20 := u3x2 h.g26.c2294 (neg2 b443) (neg2 b378)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d5734 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 30 ∨ v 18 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 169 ∨ v 164 ∨ v 154 ∨ v 168 ∨ v 163 ∨ v 153 ∨ v 427 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b429 : v 429 := u14x1 (d5725 v h) (neg2 b444) b18 b166 b151 b169 b154 b168 b153 b427 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b162 : v 162 := u6x3 h.g9.c850 b42 b160 b161 b163 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d5735 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 146 ∨ v 169 ∨ v 164 ∨ v 149 ∨ v 114 ∨ v 168 ∨ v 163 ∨ v 153 ∨ v 148 ∨ v 113 ∨ ¬ v 209 ∨ ¬ v 378 ∨ v 475 ∨ v 476 ∨ v 171 ∨ ¬ v 379 ∨ v 6 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b412 : ¬ v 412 := u19x0 (d5732 v h) b18 b166 b161 b151 b146 b169 b164 b149 b154 b168 b163 b153 b148 b459 b6 (neg2 b29) (neg2 b9) (neg2 b2)
  have b281 : v 281 := u18x0 (d5733 v h) b412 b18 b166 b151 b169 (neg2 b101) b168 b153 (neg2 b378) b475 b476 (neg2 b379) b27 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b80 : ¬ v 80 := u7x6 (d4872 v h) (neg2 b209) b609 b242 b241 (neg2 b478) b240
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b444 : ¬ v 444 := u17x0 (d5734 v h) (neg2 b30) b18 b166 b161 b151 b169 b164 b154 b168 b163 b153 b427 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b20 : v 20 := u3x2 h.g26.c2294 (neg2 b443) (neg2 b378)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  exact u6x6 h.g7.c670 b17 b110 b111 b112 b113 b114

theorem d5736 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 576 ∨ v 544 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 507 ∨ v 63 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b545 : ¬ v 545 := u3x0 h.g31.c2732 (neg2 b299) b10
  have b577 : ¬ v 577 := u3x0 h.g35.c3070 (neg2 b299) b21
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d5737 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 19 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 507 ∨ v 63 ∨ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b414 : ¬ v 414 := u10x0 (d5736 v h) b576 b544 b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b10
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b4 : v 4 := u3x2 h.g31.c2729 (neg2 b545) (neg2 b281)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b22 : v 22 := u3x2 h.g35.c3071 (neg2 b577) (neg2 b305)
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d5738 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 444 ∨ v 443 ∨ v 475 ∨ v 476 ∨ v 6 ∨ v 26 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5739 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 460 ∨ v 21 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 169 ∨ v 164 ∨ v 154 ∨ v 168 ∨ v 163 ∨ v 153 ∨ v 459 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b459 : ¬ v 459 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b53 : ¬ v 53 := u9x0 (d5731 v h) (neg2 b30) b165 b166 b169 b168 (neg2 b29) (neg2 b9) (neg2 b2)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b162 : v 162 := u6x3 h.g9.c850 b42 b160 b161 b163 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d5740 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 507 ∨ v 476 ∨ v 135 ∨ v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b78 : ¬ v 78 := u11x0 (d5724 v h) b62 b135 b411 b6 b7 b26 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b18 : v 18 := u28x0 (d5735 v h) b166 b161 b151 b146 b169 b164 b149 b114 b168 b163 b153 b148 b113 (neg2 b209) (neg2 b378) b475 b476 b171 (neg2 b379) b6 b27 (neg2 b29) b10 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b61 : ¬ v 61 := u10x0 (d5737 v h) b19 b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u16x0 (d5739 v h) b460 b21 b166 b161 b151 b169 b164 b154 b168 b163 b153 b459 (neg2 b29) (neg2 b9) (neg2 b2)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  exact u5x5 h.g28.c2471 b26 b483 b484 b485 b486

theorem d5741 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 475 ∨ v 476 ∨ v 6 ∨ v 26 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5742 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 18 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ ¬ v 379 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b444 : v 444 := u8x1 (d5738 v h) (neg2 b414) b443 b475 b476 b6 b26 b27
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b420 : ¬ v 420 := u2x0 h.g25.c2212 (neg2 b61)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  exact u9x9 (d5719 v h) b281 b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)

theorem d5743 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ ¬ v 379 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b281 : v 281 := u12x0 (d5742 v h) b18 (neg2 b78) b475 b476 (neg2 b379) b6 b26 b27 b10 (neg2 b9) (neg2 b5)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b420 : ¬ v 420 := u2x0 h.g25.c2212 (neg2 b61)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  exact u9x9 (d5720 v h) b329 b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)

theorem d5744 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 292 ∨ v 340 ∨ v 336 ∨ v 288 ∨ v 475 ∨ v 507 ∨ v 476 ∨ v 63 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b18 : v 18 := u11x0 (d5743 v h) (neg2 b78) b475 b476 (neg2 b379) b6 b26 b27 b10 (neg2 b9) (neg2 b5)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b61 : ¬ v 61 := u10x0 (d5737 v h) b19 b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d5745 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 30 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 146 ∨ ¬ v 209 ∨ v 255 ∨ v 145 ∨ v 210 ∨ v 336 ∨ v 330 ∨ v 288 ∨ v 282 ∨ v 475 ∨ v 476 ∨ v 213 ∨ v 135 ∨ ¬ v 379 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b136 : ¬ v 136 := u8x0 (d5741 v h) b475 b476 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b412 : ¬ v 412 := u19x0 (d5732 v h) b18 b166 b161 b151 b146 b169 b164 b149 b154 b168 b163 b153 b148 b459 b6 (neg2 b29) (neg2 b9) (neg2 b2)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b378 : ¬ v 378 := u28x15 (d5735 v h) b18 b166 b161 b151 b146 b169 b164 b149 b114 b168 b163 b153 b148 b113 (neg2 b209) b475 b476 b171 (neg2 b379) b6 b27 (neg2 b29) b10 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b444 : ¬ v 444 := u17x0 (d5734 v h) (neg2 b30) b18 b166 b161 b151 b169 b164 b154 b168 b163 b153 b427 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b4 : v 4 := u13x11 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b6
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b34 : ¬ v 34 := u4x2 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b36)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b259 : v 259 := u9x5 (d5008 v h) b136 b255 b135 b34 b256 b18 b21 b6
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d5746 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 507 ∨ v 476 ∨ v 135 ∨ v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b94 : ¬ v 94 := u12x0 (d5722 v h) b135 b516 b6 b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b62 : v 62 := u13x0 (d5740 v h) b475 b507 b476 b135 b63 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b136 : ¬ v 136 := u8x0 (d5741 v h) b475 b476 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b78 : ¬ v 78 := u18x0 (d5744 v h) (neg2 b93) (neg2 b85) b292 b340 b336 b288 b475 b507 b476 b63 b6 b26 b27 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b53 : ¬ v 53 := u9x0 (d5731 v h) (neg2 b30) b165 b166 b169 b168 (neg2 b29) (neg2 b9) (neg2 b2)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b18 : v 18 := u26x0 (d5745 v h) (neg2 b30) b166 b161 b151 b146 (neg2 b209) b255 b145 b210 b336 b330 b288 b282 b475 b476 b213 b135 (neg2 b379) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b61 : ¬ v 61 := u10x0 (d5737 v h) b19 b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b414 : ¬ v 414 := u8x0 (d5738 v h) b444 b443 b475 b476 b6 b26 b27
  have b60 : ¬ v 60 := u16x0 (d5739 v h) b460 b21 b166 b161 b151 b169 b164 b154 b168 b163 b153 b459 (neg2 b29) (neg2 b9) (neg2 b2)
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d5747 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 30 ∨ v 169 ∨ v 164 ∨ v 149 ∨ v 292 ∨ v 340 ∨ v 154 ∨ ¬ v 85 ∨ v 452 ∨ v 160 ∨ v 145 ∨ ¬ v 173 ∨ v 336 ∨ v 288 ∨ v 451 ∨ v 443 ∨ v 337 ∨ v 289 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 146 ∨ v 427 ∨ v 6 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b444 : ¬ v 444 := u17x0 (d5734 v h) (neg2 b30) b18 b166 b161 b151 b169 b164 b154 b168 b163 b153 b427 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b291 : v 291 := u17x0 (d5728 v h) b451 b337 b289 b452 b443 b444 b18 b336 b288 b292 b340 (neg2 b85) (neg2 b173) b6 (neg2 b5) (neg2 b2)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b43 : ¬ v 43 := u9x0 (d5729 v h) (neg2 b19) (neg2 b22) b160 b161 b164 b163 (neg2 b5) (neg2 b2)
  exact u3x3 h.g10.c910 (neg2 b173) (neg2 b96) b43

theorem d5748 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 476 ∨ v 135 ∨ v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b94 : ¬ v 94 := u12x0 (d5722 v h) b135 b516 b6 b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b475 : v 475 := u12x0 (d5746 v h) b507 b476 b135 b63 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b452 : ¬ v 452 := u2x0 h.g26.c2338 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b18 : v 18 := u30x0 (d5747 v h) (neg2 b30) b169 b164 b149 b292 b340 b154 (neg2 b85) b452 b160 b145 (neg2 b173) b336 b288 b451 b443 b337 b289 b166 b161 b151 b146 b427 b6 (neg2 b29) b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  exact u10x10 (d5737 v h) (neg2 b61) b19 b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10

theorem d5749 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 135 ∨ v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b94 : ¬ v 94 := u12x0 (d5722 v h) b135 b516 b6 b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b507 : v 507 := u11x0 (d5748 v h) b476 b135 b63 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b160 : ¬ v 160 := u2x0 h.g9.c838 (neg2 b76)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b477 : ¬ v 477 := u4x2 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b507)
  have b478 : ¬ v 478 := u4x2 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b507)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b67 : ¬ v 67 := u3x0 h.g7.c611 (neg2 b75) b33
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b452 : ¬ v 452 := u2x0 h.g26.c2338 (neg2 b60)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b18 : v 18 := u30x0 (d5747 v h) (neg2 b30) b169 b164 b149 b292 b340 b154 (neg2 b85) b452 b160 b145 (neg2 b173) b336 b288 b451 b443 b337 b289 b166 b161 b151 b146 b427 b6 (neg2 b29) b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d5750 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b94 : ¬ v 94 := u12x0 (d5722 v h) b135 b516 b6 b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b476 : v 476 := u10x0 (d5749 v h) b135 b63 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b551 : ¬ v 551 := u3x0 h.g32.c2794 (neg2 b376) b26
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d5751 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b135 : v 135 := u9x0 (d5750 v h) b63 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  exact u5x5 h.g28.c2471 b26 b483 b484 b485 b486

theorem d5752 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 78 ∨ v 428 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b476 : v 476 := u11x3 (d5743 v h) b18 (neg2 b78) b475 (neg2 b379) b6 b26 b27 b10 (neg2 b9) (neg2 b5)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  exact u5x5 (d5657 v h) b18 b444 b443 (neg2 b329) (neg2 b281)

theorem d5753 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 444 ∨ v 19 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 336 ∨ v 288 ∨ v 135 ∨ v 6 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d5754 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 509 ∨ ¬ v 172 ∨ ¬ v 476 ∨ ¬ v 136 ∨ ¬ v 62 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 251 ∨ ¬ v 63 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b580 : v 580 := u8x1 (d5641 v h) (neg2 b136) (neg2 b94) b6 b26 b10 (neg2 b9) (neg2 b5)
  have b102 : ¬ v 102 := u13x1 (d5709 v h) (neg2 b63) b339 b291 (neg2 b172) b289 b337 (neg2 b329) (neg2 b281) (neg2 b136) (neg2 b9) (neg2 b5) (neg2 b2)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b14 : ¬ v 14 := u5x2 (d5621 v h) (neg2 b580) (neg2 b476) (neg2 b62) (neg2 b8)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b39 : ¬ v 39 := u4x3 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5755 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 476 ∨ v 19 ∨ v 21 ∨ ¬ v 62 ∨ v 289 ∨ v 337 ∨ v 607 ∨ v 507 ∨ v 443 ∨ ¬ v 377 ∨ v 251 ∨ ¬ v 63 ∨ v 6 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b136 : v 136 := u11x0 (d5753 v h) b444 b19 b289 b337 b443 b336 b288 b135 b6 b27
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b205 : ¬ v 205 := u2x0 h.g11.c1018 (neg2 b63)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b299 : ¬ v 299 := u7x0 (d4151 v h) b548 b19 b21 b460 (neg2 b58) (neg2 b86)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b208 : ¬ v 208 := u19x0 (d5754 v h) b509 (neg2 b172) (neg2 b476) (neg2 b136) (neg2 b62) b289 b337 b507 b251 (neg2 b63) b6 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b34 : v 34 := u3x2 h.g29.c2570 (neg2 b510) (neg2 b329)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d5756 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u8x0 (d5751 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b62 : v 62 := u11x1 (d5724 v h) (neg2 b78) b135 b411 b6 b7 b26 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b18 : v 18 := u9x0 (d5752 v h) (neg2 b78) b428 b6 b26 b27 b10 (neg2 b9) (neg2 b5)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b136 : v 136 := u11x0 (d5753 v h) b444 b19 b289 b337 b443 b336 b288 b135 b6 b27
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b476 : v 476 := u8x2 (d5741 v h) (neg2 b136) b475 b6 b26 b10 (neg2 b9) (neg2 b5)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b172 : ¬ v 172 := u20x0 (d5755 v h) (neg2 b476) b19 b21 (neg2 b62) b289 b337 b607 b507 b443 (neg2 b377) b251 (neg2 b63) b6 (neg2 b29) b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d5757 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 476 ∨ v 18 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u8x0 (d5751 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b78 : ¬ v 78 := u8x0 (d5756 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b348 : ¬ v 348 := u2x0 h.g21.c1846 (neg2 b63)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b379 : ¬ v 379 := u26x18 (d5745 v h) b18 (neg2 b30) b166 b161 b151 b146 (neg2 b209) b255 b145 b210 b336 b330 b288 b282 b475 b476 b213 b135 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5758 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 21 ∨ v 169 ∨ v 164 ∨ v 154 ∨ v 168 ∨ v 163 ∨ v 153 ∨ v 166 ∨ v 161 ∨ v 151 ∨ v 460 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b459 : ¬ v 459 := u2x0 h.g27.c2357 b377
  exact u16x16 (d5739 v h) (neg2 b60) b460 b21 b166 b161 b151 b169 b164 b154 b168 b163 b153 b459 (neg2 b29) (neg2 b9) (neg2 b2)

theorem d5759 (v : Nat → Prop) (h : Inputs v) : v 427 ∨ v 419 ∨ v 443 ∨ v 420 ∨ v 444 ∨ v 18 ∨ v 428 ∨ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b427 : ¬ v 427 := fun z => rejected (Or.inl z)
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b420 : ¬ v 420 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b281 : v 281 := u9x0 (d5719 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u9x0 (d5720 v h) b427 b419 b428 b420 b6 b10 (neg2 b9) (neg2 b5)
  exact u5x5 (d5657 v h) b18 b444 b443 (neg2 b329) (neg2 b281)

theorem d5760 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u8x0 (d5756 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b63 : v 63 := u8x0 (d5751 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b475 : ¬ v 475 := u16x0 (d5758 v h) b21 b169 b164 b154 b168 b163 b153 b166 b161 b151 b460 b27 (neg2 b29) (neg2 b9) (neg2 b2)
  have b476 : v 476 := u10x1 (d5757 v h) b475 b18 b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b16 : v 16 := u9x4 (d5465 v h) b443 b61 b607 b412 (neg2 b101) b608 b27 b6
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b427 : v 427 := u11x0 (d5759 v h) b419 b443 b420 b444 b18 b428 b6 b10 (neg2 b9) (neg2 b5)
  have b379 : ¬ v 379 := u2x1 h.g25.c2232 (neg2 b427)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  exact u13x13 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b4 b6

theorem d5761 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 414 ∨ v 21 ∨ v 462 ∨ v 412 ∨ v 460 ∨ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d5762 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 476 ∨ v 339 ∨ v 291 ∨ v 475 ∨ v 444 ∨ v 21 ∨ v 462 ∨ v 78 ∨ v 412 ∨ v 460 ∨ v 135 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b414 : ¬ v 414 := u8x0 (d5738 v h) b444 b443 b475 b476 b6 b26 b27
  have b379 : ¬ v 379 := u8x0 (d5761 v h) b414 b21 b462 b412 b460 b6 b10
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b444 b6

theorem d5763 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 509 ∨ v 510 ∨ v 339 ∨ v 291 ∨ v 475 ∨ v 444 ∨ v 21 ∨ v 462 ∨ ¬ v 244 ∨ v 78 ∨ v 412 ∨ v 460 ∨ v 135 ∨ v 6 ∨ v 26 ∨ v 27 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b443 : v 443 := u16x0 (d5762 v h) b476 b339 b291 b475 b444 b21 b462 b78 b412 b460 b135 b6 b26 b27 b10
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5764 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b63 : v 63 := u8x0 (d5751 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b77 : v 77 := u2x0 h.g18.c1656 (neg2 b63)
  have b348 : ¬ v 348 := u2x0 h.g21.c1846 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b78 : ¬ v 78 := u8x0 (d5756 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b53 : ¬ v 53 := u9x0 (d5731 v h) (neg2 b30) b165 b166 b169 b168 (neg2 b29) (neg2 b9) (neg2 b2)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b18 : v 18 := u8x0 (d5760 v h) b6 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b475 : ¬ v 475 := u16x0 (d5758 v h) b21 b169 b164 b154 b168 b163 b153 b166 b161 b151 b460 b27 (neg2 b29) (neg2 b9) (neg2 b2)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b476 : v 476 := u18x0 (d5763 v h) b509 b510 b339 b291 b475 b444 b21 b462 (neg2 b244) b78 b412 b460 b135 b6 b26 b27 b10
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u4x3 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b476)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b257 : v 257 := u6x3 h.g14.c1236 b21 b255 b256 b258 b259
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  exact u3x3 h.g8.c764 (neg2 b137) (neg2 b88) b34

theorem d5765 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 20 ∨ v 226 ∨ v 211 ∨ ¬ v 136 ∨ v 373 ∨ v 227 ∨ v 212 ∨ ¬ v 172 ∨ v 21 ∨ ¬ v 61 ∨ ¬ v 78 ∨ v 207 ∨ ¬ v 6 ∨ v 7 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b81 : ¬ v 81 := u10x4 (d5286 v h) (neg2 b136) b227 b225 b67 b229 (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b32 : v 32 := u11x0 (d5088 v h) b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b25 : ¬ v 25 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b32)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u12x12 (d5232 v h) b17 b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)

theorem d5766 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 21 ∨ ¬ v 444 ∨ ¬ v 78 ∨ v 135 ∨ v 18 ∨ v 411 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b59 : ¬ v 59 := u4x1 (d4372 v h) (neg2 b172) b135 b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b101 : v 101 := u20x0 (d5765 v h) (neg2 b20) b226 b211 (neg2 b136) b373 b227 b212 (neg2 b172) b21 (neg2 b61) (neg2 b78) b207 (neg2 b6) b7 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b94 : ¬ v 94 := u12x5 (d5175 v h) b18 b26 (neg2 b86) b286 b334 b283 b331 b412 b411 b330 b282
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  exact u12x12 (d5232 v h) b17 b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)

theorem d5767 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 14 ∨ ¬ v 31 ∨ v 60 ∨ v 435 ∨ v 427 ∨ ¬ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  exact u4x4 h.g6.c500 (neg2 b29) (neg2 b31) (neg2 b53) (neg2 b55)

theorem d5768 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 35 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 101 ∨ v 190 ∨ v 185 ∨ v 191 ∨ v 186 ∨ v 608 ∨ v 60 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ v 427 ∨ v 26 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b281 : v 281 := u8x0 (d5767 v h) b14 (neg2 b31) b60 b435 b427 (neg2 b29) b10
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d5769 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 444 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ v 18 ∨ ¬ v 379 ∨ ¬ v 6 ∨ v 26 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b86 : v 86 := u20x0 (d5768 v h) b35 (neg2 b36) b194 (neg2 b101) b190 b185 b191 b186 b608 b60 (neg2 b78) b475 b476 b427 b26 b27 (neg2 b29) b10 (neg2 b8)
  have b332 : ¬ v 332 := u3x0 h.g19.c1732 (neg2 b86) b18
  have b284 : ¬ v 284 := u3x0 h.g15.c1360 (neg2 b86) b18
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5770 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 94 ∨ v 209 ∨ v 28 ∨ v 392 ∨ v 206 ∨ ¬ v 61 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ v 7 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b552 : ¬ v 552 := u3x0 h.g32.c2804 (neg2 b61) b27
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b293 : ¬ v 293 := u13x0 (d5540 v h) b580 b552 b209 b391 b206 b392 b579 b551 b205 b28 b25 b7
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b581 : v 581 := u8x2 (d5275 v h) (neg2 b61) b477 (neg2 b94) b579 b475 b28 b27
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u5x5 h.g23.c2104 b7 b391 b392 b393 b394

theorem d5771 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 25 ∨ ¬ v 94 ∨ ¬ v 58 ∨ ¬ v 20 ∨ v 226 ∨ v 211 ∨ v 227 ∨ v 212 ∨ ¬ v 172 ∨ ¬ v 61 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 7 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  exact u11x11 (d5088 v h) b32 b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318

theorem d5772 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 28 ∨ ¬ v 58 ∨ ¬ v 20 ∨ v 226 ∨ v 211 ∨ v 392 ∨ ¬ v 172 ∨ ¬ v 61 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 411 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : v 25 := u12x0 (d5770 v h) (neg2 b94) b209 b28 b392 b206 (neg2 b61) (neg2 b78) b475 b476 b7 b27
  have b101 : v 101 := u18x0 (d5771 v h) (neg2 b25) (neg2 b94) (neg2 b58) (neg2 b20) b226 b211 b227 b212 (neg2 b172) (neg2 b61) (neg2 b78) (neg2 b6) b7 b10 (neg2 b8) (neg2 b5) (neg2 b3)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  exact u12x12 (d5175 v h) b18 b26 (neg2 b86) b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5773 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 78 ∨ v 135 ∨ v 475 ∨ v 476 ∨ v 18 ∨ ¬ v 379 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b173 : ¬ v 173 := u16x0 (d5769 v h) (neg2 b444) b283 b331 (neg2 b78) b475 b476 b18 (neg2 b379) (neg2 b6) b26 (neg2 b29) b10 (neg2 b9) (neg2 b8) (neg2 b5)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b59 : ¬ v 59 := u4x1 (d4372 v h) (neg2 b172) b135 b18
  have b21 : v 21 := u13x1 (d5766 v h) (neg2 b172) (neg2 b444) (neg2 b78) b135 b18 b411 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b209 : v 209 := u24x0 (d5772 v h) b28 (neg2 b58) (neg2 b20) b226 b211 b392 (neg2 b172) (neg2 b61) b283 b331 (neg2 b78) b475 b476 b18 b411 (neg2 b6) b7 b26 b27 b10 (neg2 b8) (neg2 b5) (neg2 b3)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b94 : ¬ v 94 := u12x5 (d5175 v h) b18 b26 (neg2 b86) b286 b334 b283 b331 b412 b411 b330 b282
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  exact u12x12 (d5232 v h) b17 b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)

theorem d5774 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 135 ∨ v 475 ∨ v 476 ∨ v 18 ∨ ¬ v 379 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b444 : ¬ v 444 := u13x0 (d5773 v h) (neg2 b78) b135 b475 b476 b18 (neg2 b379) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b329 : ¬ v 329 := u8x0 (d5726 v h) b443 b444 b18 b475 b476 b26 b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d5775 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 136 ∨ v 135 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d5776 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 14 ∨ ¬ v 31 ∨ v 60 ∨ v 332 ∨ v 334 ∨ v 333 ∨ v 330 ∨ ¬ v 379 ∨ ¬ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b435 : v 435 := u8x4 (d5767 v h) b281 b14 (neg2 b31) b60 b427 (neg2 b29) b10
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b381 : ¬ v 381 := u2x1 h.g25.c2254 (neg2 b435)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b83 : ¬ v 83 := u2x1 h.g33.c2957 b381
  have b331 : v 331 := u6x2 h.g19.c1705 (neg2 b329) b330 b332 b333 b334
  exact u2x2 h.g19.c1721 (neg2 b331) b83

theorem d5777 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 35 ∨ v 192 ∨ v 187 ∨ v 332 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 101 ∨ v 333 ∨ v 330 ∨ v 475 ∨ v 476 ∨ v 18 ∨ ¬ v 379 ∨ v 26 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b281 : v 281 := u11x0 (d5776 v h) b14 (neg2 b31) b60 b332 b334 b333 b330 (neg2 b379) (neg2 b29) b10
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d5778 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 612 ∨ v 303 ∨ v 351 ∨ v 443 ∨ v 444 ∨ v 253 ∨ v 35 ∨ v 302 ∨ v 350 ∨ v 252 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ v 348 ∨ v 300 ∨ v 250 ∨ v 508 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b37 : ¬ v 37 := u4x2 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b40)
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5779 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 84 ∨ ¬ v 80 ∨ v 15 ∨ v 212 ∨ v 213 ∨ ¬ v 209 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b595 : ¬ v 595 := u2x0 h.g37.c3260 (neg2 b80)
  have b567 : ¬ v 567 := u2x0 h.g34.c2963 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b341 : v 341 := u10x0 (d5450 v h) b212 b214 b62 b26 b27 b213 b7 (neg2 b5) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b317 : ¬ v 317 := u3x1 h.g31.c2693 (neg2 b541) b15
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  exact u7x7 (d4872 v h) (neg2 b209) b609 b242 b241 (neg2 b478) b240 (neg2 b80)

theorem d5781 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 443 ∨ v 444 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 26 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d5782 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 412 ∨ v 303 ∨ v 351 ∨ v 443 ∨ v 444 ∨ v 253 ∨ v 35 ∨ v 302 ∨ v 350 ∨ v 252 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ v 348 ∨ v 300 ∨ v 250 ∨ v 508 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b612 : v 612 := u22x1 (d5778 v h) (neg2 b15) b303 b351 b443 b444 b253 b35 b302 b350 b252 b304 b352 (neg2 b102) b348 b300 b250 b508 (neg2 b6) b10 (neg2 b9) (neg2 b5)
  have b66 : ¬ v 66 := u3x1 h.g24.c2181 (neg2 b412) b16
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d5783 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 373 ∨ v 374 ∨ v 214 ∨ v 212 ∨ v 213 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b341 : v 341 := u10x0 (d5450 v h) b212 b214 b62 b26 b27 b213 b7 (neg2 b5) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d5784 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ v 253 ∨ v 35 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ ¬ v 137 ∨ v 213 ∨ ¬ v 209 ∨ ¬ v 93 ∨ v 348 ∨ v 300 ∨ v 250 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 63 ∨ v 1 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b329 : ¬ v 329 := u8x0 (d5726 v h) b443 b444 b18 b475 b476 b26 b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b281 : ¬ v 281 := u8x0 (d5781 v h) b443 b444 b475 b476 b18 b26 b27
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b15 : ¬ v 15 := u22x0 (d5782 v h) (neg2 b412) b303 b351 b443 b444 b253 b35 b302 b350 b252 b304 b352 (neg2 b102) b348 b300 b250 b508 (neg2 b6) b10 (neg2 b9) (neg2 b5)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3562 (neg2 b69) (neg2 b137) (neg2 b412)
  have b373 : ¬ v 373 := u16x0 (d5779 v h) (neg2 b84) (neg2 b80) b15 b212 b213 (neg2 b209) b475 b476 b18 b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b375 : ¬ v 375 := u4x2 h.g40.c3563 (neg2 b69) (neg2 b137) (neg2 b412)
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d5785 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 21 ∨ v 444 ∨ v 253 ∨ v 35 ∨ v 149 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ ¬ v 137 ∨ v 213 ∨ v 148 ∨ ¬ v 209 ∨ v 348 ∨ v 300 ∨ v 250 ∨ v 151 ∨ v 146 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 63 ∨ v 1 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b329 : ¬ v 329 := u8x0 (d5726 v h) b443 b444 b18 b475 b476 b26 b27
  have b281 : ¬ v 281 := u8x0 (d5781 v h) b443 b444 b475 b476 b18 b26 b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b15 : ¬ v 15 := u22x0 (d5782 v h) (neg2 b412) b303 b351 b443 b444 b253 b35 b302 b350 b252 b304 b352 (neg2 b102) b348 b300 b250 b508 (neg2 b6) b10 (neg2 b9) (neg2 b5)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3563 (neg2 b69) (neg2 b137) (neg2 b412)
  have b374 : ¬ v 374 := u4x2 h.g40.c3562 (neg2 b69) (neg2 b137) (neg2 b412)
  have b373 : ¬ v 373 := u16x0 (d5779 v h) (neg2 b84) (neg2 b80) b15 b212 b213 (neg2 b209) b475 b476 b18 b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d5786 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 475 ∨ v 476 ∨ v 18 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : ¬ v 78 := u12x0 (d5774 v h) b135 b475 b476 b18 (neg2 b379) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b300 : ¬ v 300 := u3x0 h.g17.c1479 (neg2 b72) b10
  have b348 : ¬ v 348 := u3x0 h.g21.c1851 (neg2 b72) b10
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b444 : ¬ v 444 := u19x0 (d5777 v h) b35 b192 b187 b332 (neg2 b36) b194 (neg2 b101) b333 b330 b475 b476 b18 (neg2 b379) b26 b27 (neg2 b29) b10 (neg2 b8)
  have b21 : v 21 := u27x0 (d5784 v h) b444 b253 b35 b304 b352 (neg2 b102) (neg2 b137) b213 (neg2 b209) (neg2 b93) b348 b300 b250 b475 b476 b18 b63 b1 (neg2 b6) b7 b26 b27 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b443 : v 443 := u30x0 (d5785 v h) (neg2 b21) b444 b253 b35 b149 b304 b352 (neg2 b102) (neg2 b137) b213 b148 (neg2 b209) b348 b300 b250 b151 b146 b475 b476 b18 b63 b1 (neg2 b6) b7 (neg2 b29) b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b214 : v 214 := u5x2 (d5452 v h) b376 b212 b213 b7
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d5787 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 476 ∨ v 18 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b135 : v 135 := u11x0 (d5786 v h) b475 b476 b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u8x0 (d5726 v h) b443 b444 b18 b475 b476 b26 b27
  have b281 : ¬ v 281 := u8x0 (d5781 v h) b443 b444 b475 b476 b18 b26 b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5788 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 18 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b135 : ¬ v 135 := u3x0 h.g8.c747 (neg2 b73) b18
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b214 : v 214 := u5x2 (d5452 v h) b376 b212 b213 b7
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d5789 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 102 ∨ v 283 ∨ v 331 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 412 ∨ v 330 ∨ v 282 ∨ v 18 ∨ v 411 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  exact u12x12 (d5175 v h) b18 b26 (neg2 b86) b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5790 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 209 ∨ v 18 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b475 : ¬ v 475 := u10x0 (d5788 v h) b18 (neg2 b6) b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5)
  have b476 : v 476 := u10x1 (d5787 v h) b475 b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b136 : v 136 := u4x1 (d5775 v h) (neg2 b172) b135 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b551 : ¬ v 551 := u3x0 h.g32.c2794 (neg2 b376) b26
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b34 : v 34 := u12x0 (d5789 v h) (neg2 b102) b283 b331 (neg2 b86) (neg2 b94) b412 b330 b282 b18 b411 b26
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  have b40 : ¬ v 40 := u4x3 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36)
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b28 : ¬ v 28 := u4x2 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b32)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b293 : ¬ v 293 := u13x0 (d5540 v h) b580 b552 b209 b391 b206 b392 b579 b551 b205 b28 b25 b7
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b582 : ¬ v 582 := u12x0 (d5563 v h) b435 b31 b14 (neg2 b13) b427 b428 b477 b475 b26 b10 (neg2 b9)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b533 : ¬ v 533 := u2x0 h.g30.c2636 (neg2 b311)
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b534 : v 534 := u5x4 h.g30.c2641 b39 b531 b532 b533
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d5791 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 18 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b475 : ¬ v 475 := u10x0 (d5788 v h) b18 (neg2 b6) b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5)
  have b476 : v 476 := u10x1 (d5787 v h) b475 b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x1 (d5775 v h) (neg2 b172) b135 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b101 : v 101 := u10x0 (d5790 v h) b209 b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  exact u12x12 (d5175 v h) b18 b26 (neg2 b86) b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5792 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 35 ∨ ¬ v 102 ∨ v 286 ∨ v 334 ∨ ¬ v 476 ∨ v 18 ∨ v 63 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b136 : v 136 := u4x1 (d5775 v h) (neg2 b172) b135 b18
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b332 : ¬ v 332 := u3x0 h.g19.c1732 (neg2 b86) b18
  have b284 : ¬ v 284 := u3x0 h.g15.c1360 (neg2 b86) b18
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b94 : ¬ v 94 := u10x6 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 b330 b282 b4
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5793 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 283 ∨ v 331 ∨ v 333 ∨ v 285 ∨ v 286 ∨ v 334 ∨ v 412 ∨ v 330 ∨ v 282 ∨ v 18 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b332 : ¬ v 332 := u3x0 h.g19.c1732 (neg2 b86) b18
  have b284 : ¬ v 284 := u3x0 h.g15.c1360 (neg2 b86) b18
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5794 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 192 ∨ v 187 ∨ v 435 ∨ v 35 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 101 ∨ v 452 ∨ v 60 ∨ ¬ v 62 ∨ v 18 ∨ v 427 ∨ v 26 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b281 : v 281 := u8x0 (d5767 v h) b14 (neg2 b31) b60 b435 b427 (neg2 b29) b10
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b335 : v 335 := u2x1 h.g26.c2342 (neg2 b454)
  exact u3x3 h.g38.c3414 (neg2 b610) (neg2 b335) b27

theorem d5795 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 253 ∨ v 213 ∨ v 333 ∨ v 285 ∨ v 138 ∨ v 148 ∨ v 149 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 101 ∨ v 452 ∨ v 211 ∨ v 60 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 379 ∨ v 4 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b86 : ¬ v 86 := u12x0 (d5793 v h) b283 b331 b333 b285 b286 b334 b412 b330 b282 b18 b411
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : v 79 := u18x0 (d5794 v h) b192 b187 b435 b35 (neg2 b36) b194 (neg2 b101) b452 b60 (neg2 b62) b18 b427 b26 b27 (neg2 b29) b10 (neg2 b8)
  have b146 : ¬ v 146 := u2x0 h.g9.c798 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d5796 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b475 : ¬ v 475 := u10x0 (d5788 v h) b18 (neg2 b6) b7 b26 b27 b10 (neg2 b9) (neg2 b8) (neg2 b5)
  have b476 : v 476 := u10x1 (d5787 v h) b475 b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b209 : v 209 := u9x0 (d5791 v h) b18 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b172 : ¬ v 172 := u15x0 (d5792 v h) b35 (neg2 b102) b286 b334 (neg2 b476) b18 b63 (neg2 b6) b7 (neg2 b29) b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b78 : ¬ v 78 := u26x0 (d5795 v h) b253 b213 b333 b285 b138 b148 b149 (neg2 b36) b194 (neg2 b101) b452 b211 b60 (neg2 b62) b18 (neg2 b379) b4 (neg2 b6) b7 b26 b27 (neg2 b29) b10 (neg2 b8) (neg2 b5)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5797 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 172 ∨ ¬ v 444 ∨ v 101 ∨ ¬ v 78 ∨ v 21 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  exact u20x20 (d5765 v h) b101 (neg2 b20) b226 b211 (neg2 b136) b373 b227 b212 (neg2 b172) b21 (neg2 b61) (neg2 b78) b207 (neg2 b6) b7 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5798 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 101 ∨ ¬ v 78 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b136 : ¬ v 136 := u12x0 (d5797 v h) (neg2 b172) (neg2 b444) b101 (neg2 b78) b21 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5799 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 35 ∨ ¬ v 86 ∨ v 225 ∨ v 255 ∨ v 220 ∨ v 250 ∨ v 67 ∨ ¬ v 136 ∨ v 101 ∨ v 251 ∨ v 173 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b171 : ¬ v 171 := u3x0 (d4719 v h) b67 b17
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : ¬ v 81 := u10x4 (d5286 v h) (neg2 b136) b227 b225 b67 b229 (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d5800 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 136 ∨ v 444 ∨ v 101 ∨ v 251 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u19x0 (d5799 v h) b35 (neg2 b86) b225 b255 b220 b250 b67 (neg2 b136) b101 b251 b173 (neg2 b18) (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d5801 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 286 ∨ v 334 ∨ ¬ v 35 ∨ v 225 ∨ v 330 ∨ v 282 ∨ v 226 ∨ v 229 ∨ v 283 ∨ v 331 ∨ v 412 ∨ v 411 ∨ ¬ v 6 ∨ v 26 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b227 : v 227 := u9x1 (d5660 v h) (neg2 b35) (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b87 : v 87 := u2x1 h.g12.c1103 (neg2 b227)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  exact u12x12 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5802 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 102 ∨ v 225 ∨ v 210 ∨ v 330 ∨ v 282 ∨ v 226 ∨ v 211 ∨ v 101 ∨ ¬ v 78 ∨ v 411 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b213 : ¬ v 213 := u17x0 (d5801 v h) b286 b334 (neg2 b35) b225 b330 b282 b226 b229 b283 b331 b412 b411 (neg2 b6) b26 (neg2 b8) (neg2 b5)
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b94 : ¬ v 94 := u10x6 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 b330 b282 b4
  have b227 : ¬ v 227 := u2x0 h.g12.c1105 b38
  have b228 : ¬ v 228 := u2x0 h.g12.c1106 b94
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d5803 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 20 ∨ v 289 ∨ v 337 ∨ v 340 ∨ v 292 ∨ v 220 ∨ v 336 ∨ v 288 ∨ v 221 ∨ v 444 ∨ v 224 ∨ v 443 ∨ ¬ v 18 ∨ v 27 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5804 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 136 ∨ v 101 ∨ ¬ v 78 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b444 : ¬ v 444 := u11x0 (d5798 v h) b101 (neg2 b78) b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b35 : ¬ v 35 := u17x0 (d5802 v h) (neg2 b102) b225 b210 b330 b282 b226 b211 b101 (neg2 b78) b411 (neg2 b6) b7 b26 (neg2 b8) (neg2 b5) (neg2 b2)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b86 : ¬ v 86 := u15x1 (d5800 v h) b35 (neg2 b102) (neg2 b136) b444 b101 b251 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b213 : ¬ v 213 := u16x0 (d5803 v h) b20 b289 b337 b340 b292 b220 b336 b288 b221 b444 b224 b443 (neg2 b18) b27 (neg2 b2)
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5805 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 35 ∨ v 259 ∨ v 254 ∨ v 225 ∨ v 255 ∨ v 220 ∨ v 250 ∨ v 67 ∨ ¬ v 136 ∨ v 101 ∨ v 251 ∨ v 173 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b86 : ¬ v 86 := u19x2 (d5799 v h) (neg2 b13) b35 b225 b255 b220 b250 b67 (neg2 b136) b101 b251 b173 (neg2 b18) (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  exact u6x6 h.g14.c1236 b21 b255 b256 b257 b258 b259

theorem d5806 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 259 ∨ v 254 ∨ v 255 ∨ v 250 ∨ v 67 ∨ v 170 ∨ v 251 ∨ v 173 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 27 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u2x2 h.g14.c1232 (neg2 b258) b23

theorem d5807 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 101 ∨ ¬ v 78 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b102 : ¬ v 102 := u12x0 (d5804 v h) (neg2 b136) b101 (neg2 b78) b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b212 : ¬ v 212 := u17x0 (d5806 v h) b259 b254 b255 b250 b67 b170 b251 b173 b21 (neg2 b18) (neg2 b6) b27 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : v 213 := u6x4 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b35 : v 35 := u20x1 (d5805 v h) (neg2 b13) b259 b254 b225 b255 b220 b250 b67 (neg2 b136) b101 b251 b173 (neg2 b18) (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b227 : v 227 := u9x1 (d5660 v h) (neg2 b35) (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b88 : ¬ v 88 := u2x1 h.g12.c1104 (neg2 b227)
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d5808 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b595 : ¬ v 595 := u2x0 h.g37.c3258 (neg2 b78)
  have b567 : ¬ v 567 := u2x0 h.g33.c2961 (neg2 b78)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b341 : v 341 := u7x1 (d5448 v h) (neg2 b78) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b293 : v 293 := u7x1 (d5451 v h) (neg2 b78) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  exact u11x11 (d5556 v h) (neg2 b293) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7

theorem d5809 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 35 ∨ ¬ v 16 ∨ v 258 ∨ ¬ v 102 ∨ v 71 ∨ v 70 ∨ ¬ v 86 ∨ v 444 ∨ v 255 ∨ v 67 ∨ ¬ v 377 ∨ v 443 ∨ v 21 ∨ v 508 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b256 : v 256 := u6x2 h.g14.c1236 b21 b255 b257 b258 b259
  have b81 : v 81 := u2x1 h.g14.c1225 (neg2 b256)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d5810 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 16 ∨ v 258 ∨ v 223 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ v 71 ∨ v 70 ∨ ¬ v 86 ∨ v 444 ∨ v 224 ∨ v 255 ∨ v 220 ∨ v 336 ∨ v 288 ∨ v 67 ∨ ¬ v 377 ∨ v 443 ∨ v 19 ∨ v 21 ∨ v 508 ∨ v 27 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b20 : ¬ v 20 := u17x0 (d5809 v h) b35 (neg2 b16) b258 (neg2 b102) b71 b70 (neg2 b86) b444 b255 b67 (neg2 b377) b443 b21 b508 (neg2 b8) (neg2 b3)
  have b221 : v 221 := u6x2 h.g12.c1098 b20 b220 b222 b223 b224
  have b80 : v 80 := u2x1 h.g12.c1087 (neg2 b221)
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d5811 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 102 ∨ v 332 ∨ v 284 ∨ ¬ v 94 ∨ v 330 ∨ v 282 ∨ v 283 ∨ v 331 ∨ v 412 ∨ v 411 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  exact u12x12 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5812 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 35 ∨ ¬ v 102 ∨ v 252 ∨ v 339 ∨ v 291 ∨ v 71 ∨ v 70 ∨ ¬ v 86 ∨ v 444 ∨ v 224 ∨ v 255 ∨ v 220 ∨ v 250 ∨ v 336 ∨ v 288 ∨ v 67 ∨ ¬ v 377 ∨ v 251 ∨ v 443 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : ¬ v 16 := u25x1 (d5810 v h) b35 b258 b223 (neg2 b102) b339 b291 b71 b70 (neg2 b86) b444 b224 b255 b220 b336 b288 b67 (neg2 b377) b443 b19 b21 b508 b27 (neg2 b8) (neg2 b3)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d5813 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 332 ∨ v 284 ∨ v 252 ∨ v 212 ∨ ¬ v 94 ∨ v 71 ∨ v 70 ∨ ¬ v 86 ∨ v 444 ∨ v 224 ∨ v 214 ∨ ¬ v 78 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : v 34 := u12x0 (d5811 v h) (neg2 b102) b332 b284 (neg2 b94) b330 b282 b283 b331 b412 b411 b26
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b13 : ¬ v 13 := u28x0 (d5812 v h) b35 (neg2 b102) b252 b339 b291 b71 b70 (neg2 b86) b444 b224 b255 b220 b250 b336 b288 b67 (neg2 b377) b251 b443 (neg2 b18) b508 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d5814 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 78 ∨ v 476 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b444 : ¬ v 444 := u11x0 (d5798 v h) b101 (neg2 b78) b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u11x0 (d5807 v h) b101 (neg2 b78) b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b102 : ¬ v 102 := u20x0 (d5813 v h) b332 b284 b252 b212 (neg2 b94) b71 b70 (neg2 b86) b444 b224 b214 (neg2 b78) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b580 : ¬ v 580 := u5x0 (d5676 v h) b213 b214 b212 b7
  have b341 : ¬ v 341 := u8x1 (d5608 v h) (neg2 b211) (neg2 b137) b540 b392 b67 b1 b7
  have b329 : ¬ v 329 := u9x0 (d5423 v h) b580 b476 (neg2 b14) (neg2 b94) b579 b475 b26 (neg2 b8)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d5815 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 580 ∨ ¬ v 101 ∨ v 360 ∨ v 312 ∨ ¬ v 78 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5816 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 209 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b13 : ¬ v 13 := u14x0 (d5815 v h) (neg2 b94) (neg2 b86) b580 (neg2 b101) b360 b312 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b29) (neg2 b9) (neg2 b5) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b612 : v 612 := u11x3 (d5088 v h) b32 b368 b320 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d5817 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 327 ∨ v 279 ∨ v 280 ∨ v 328 ∨ v 71 ∨ v 70 ∨ ¬ v 86 ∨ v 373 ∨ v 324 ∨ v 276 ∨ v 67 ∨ v 372 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u12x12 (d5232 v h) b17 b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)

theorem d5818 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 373 ∨ ¬ v 62 ∨ ¬ v 78 ∨ v 443 ∨ v 575 ∨ ¬ v 18 ∨ v 411 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b580 : v 580 := u14x3 (d5815 v h) (neg2 b13) (neg2 b94) (neg2 b86) (neg2 b101) b360 b312 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b29) (neg2 b9) (neg2 b5) (neg2 b2)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b314 : ¬ v 314 := u3x0 h.g18.c1586 (neg2 b86) b23
  have b362 : ¬ v 362 := u3x0 h.g22.c1958 (neg2 b86) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b35 : ¬ v 35 := u17x3 (d5801 v h) (neg2 b213) b286 b334 b225 b330 b282 b226 b229 b283 b331 b412 b411 (neg2 b6) b26 (neg2 b8) (neg2 b5)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b17 : v 17 := u14x0 (d5817 v h) b327 b279 b280 b328 b71 b70 (neg2 b86) b373 b324 b276 b67 b372 b1
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b191 : v 191 := u6x2 h.g11.c974 b35 b190 b192 b193 b194
  have b79 : v 79 := u2x1 h.g11.c963 (neg2 b191)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d5819 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 444 ∨ v 292 ∨ v 340 ∨ v 336 ∨ v 288 ∨ v 443 ∨ v 19 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d5820 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 94 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 62 ∨ v 301 ∨ v 349 ∨ ¬ v 78 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b302 : ¬ v 302 := u3x0 h.g17.c1495 (neg2 b86) b21
  have b350 : ¬ v 350 := u3x0 h.g21.c1867 (neg2 b86) b21
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b612 : v 612 := u11x3 (d5088 v h) b32 b368 b320 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b36 : v 36 := u3x2 h.g39.c3440 (neg2 b612) (neg2 b62)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5821 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 213 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 62 ∨ v 301 ∨ v 349 ∨ ¬ v 78 ∨ v 443 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b80 : ¬ v 80 := u11x0 (d5819 v h) (neg2 b94) (neg2 b86) b444 b292 b340 b336 b288 b443 b19 b27
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b15 : ¬ v 15 := u16x0 (d5820 v h) (neg2 b94) (neg2 b86) (neg2 b102) (neg2 b101) (neg2 b62) b301 b349 (neg2 b78) (neg2 b18) b508 (neg2 b6) (neg2 b29) (neg2 b9) (neg2 b5) (neg2 b2)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  exact u10x10 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 (neg2 b94) b330 b282 b4

theorem d5822 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b444 : ¬ v 444 := u12x0 (d5816 v h) (neg2 b102) (neg2 b101) (neg2 b78) b209 (neg2 b18) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b213 : ¬ v 213 := u18x0 (d5818 v h) (neg2 b86) b444 (neg2 b102) (neg2 b101) b373 (neg2 b62) (neg2 b78) b443 b575 (neg2 b18) b411 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : ¬ v 94 := u19x0 (d5821 v h) b213 (neg2 b86) b444 (neg2 b102) (neg2 b101) (neg2 b62) b301 b349 (neg2 b78) b443 (neg2 b18) b508 (neg2 b6) b7 (neg2 b29) (neg2 b9) (neg2 b5) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5823 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 226 ∨ v 289 ∨ v 337 ∨ v 221 ∨ ¬ v 17 ∨ v 444 ∨ v 229 ∨ v 292 ∨ v 340 ∨ v 286 ∨ v 334 ∨ v 225 ∨ v 220 ∨ v 250 ∨ v 336 ∨ v 330 ∨ v 288 ∨ v 282 ∨ v 283 ∨ v 331 ∨ v 412 ∨ v 251 ∨ v 443 ∨ ¬ v 18 ∨ v 411 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b224 : v 224 := u16x11 (d5803 v h) (neg2 b213) b20 b289 b337 b340 b292 b220 b336 b288 b221 b444 b443 (neg2 b18) b27 (neg2 b2)
  have b35 : ¬ v 35 := u17x3 (d5801 v h) (neg2 b213) b286 b334 b225 b330 b282 b226 b229 b283 b331 b412 b411 (neg2 b6) b26 (neg2 b8) (neg2 b5)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b290 : ¬ v 290 := u3x0 h.g16.c1407 (neg2 b88) b35
  have b338 : ¬ v 338 := u3x0 h.g20.c1779 (neg2 b88) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5824 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 94 ∨ v 286 ∨ v 334 ∨ v 330 ∨ v 282 ∨ ¬ v 78 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  exact u10x10 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 (neg2 b94) b330 b282 b4

theorem d5825 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 208 ∨ v 222 ∨ v 339 ∨ v 291 ∨ v 213 ∨ v 289 ∨ v 337 ∨ v 256 ∨ v 221 ∨ ¬ v 136 ∨ ¬ v 17 ∨ v 444 ∨ v 292 ∨ v 340 ∨ ¬ v 62 ∨ v 251 ∨ v 443 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 7 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b22 : ¬ v 22 := u13x0 (d5617 v h) (neg2 b17) (neg2 b18) (neg2 b136) b253 b213 (neg2 b62) (neg2 b6) b7 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b252 : v 252 := u6x3 h.g14.c1222 b10 b250 b251 b253 b254
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b290 : ¬ v 290 := u3x0 h.g16.c1407 (neg2 b88) b35
  have b338 : ¬ v 338 := u3x0 h.g20.c1779 (neg2 b88) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5826 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 213 ∨ v 211 ∨ v 289 ∨ v 337 ∨ v 256 ∨ v 221 ∨ ¬ v 136 ∨ ¬ v 17 ∨ v 444 ∨ v 292 ∨ v 340 ∨ v 286 ∨ v 334 ∨ ¬ v 78 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b15 : ¬ v 15 := u27x0 (d5825 v h) (neg2 b208) b222 b339 b291 b213 b289 b337 b256 b221 (neg2 b136) (neg2 b17) b444 b292 b340 (neg2 b62) b251 b443 b21 (neg2 b18) (neg2 b6) b7 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d5827 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 207 ∨ v 223 ∨ v 213 ∨ v 289 ∨ v 337 ∨ v 256 ∨ v 221 ∨ ¬ v 136 ∨ ¬ v 17 ∨ v 444 ∨ ¬ v 62 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b214 : v 214 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b253 : v 253 := u13x4 (d5617 v h) (neg2 b22) (neg2 b17) (neg2 b18) (neg2 b136) b213 (neg2 b62) (neg2 b6) b7 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b258 : v 258 := u18x1 (d5620 v h) (neg2 b214) b289 b337 (neg2 b95) b21 b444 b443 b256 (neg2 b18) (neg2 b207) b255 b336 b288 b27 (neg2 b6) (neg2 b8) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u2x2 h.g14.c1232 (neg2 b258) b23

theorem d5828 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 95 ∨ v 338 ∨ v 290 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 292 ∨ v 340 ∨ v 336 ∨ v 288 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5829 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b444 : ¬ v 444 := u12x0 (d5816 v h) (neg2 b102) (neg2 b101) (neg2 b78) b209 (neg2 b18) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b86 : ¬ v 86 := u12x0 (d5822 v h) (neg2 b102) (neg2 b101) (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b213 : ¬ v 213 := u32x0 (d5823 v h) b226 b289 b337 b221 (neg2 b17) b444 b229 b292 b340 b286 b334 b225 b220 b250 b336 b330 b288 b282 b283 b331 b412 b251 b443 (neg2 b18) b411 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : ¬ v 94 := u23x0 (d5826 v h) b213 b211 b289 b337 b256 b221 (neg2 b136) (neg2 b17) b444 b292 b340 b286 b334 (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b228 : ¬ v 228 := u2x0 h.g12.c1106 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b214 : ¬ v 214 := u19x0 (d5827 v h) (neg2 b207) b223 b213 b289 b337 b256 b221 (neg2 b136) (neg2 b17) b444 (neg2 b62) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : v 35 := u12x0 (d5828 v h) (neg2 b95) b338 b290 b289 b337 b444 b292 b340 b336 b288 b443
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b227 : v 227 := u6x3 h.g12.c1112 b36 b225 b226 b228 b229
  exact u2x2 h.g12.c1105 (neg2 b227) b38

theorem d5830 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 259 ∨ v 254 ∨ v 244 ∨ ¬ v 62 ∨ v 241 ∨ v 251 ∨ v 209 ∨ v 21 ∨ ¬ v 6 ∨ v 27 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20) (neg2 b23)

theorem d5831 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 35 ∨ ¬ v 95 ∨ v 444 ∨ v 292 ∨ v 340 ∨ v 336 ∨ v 288 ∨ v 170 ∨ v 173 ∨ v 443 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b290 : ¬ v 290 := u3x0 h.g16.c1407 (neg2 b88) b35
  have b338 : ¬ v 338 := u3x0 h.g20.c1779 (neg2 b88) b35
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  exact u12x12 (d5828 v h) b35 (neg2 b95) b338 b290 b289 b337 b444 b292 b340 b336 b288 b443

theorem d5832 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 14 ∨ v 279 ∨ v 327 ∨ v 70 ∨ v 71 ∨ ¬ v 94 ∨ v 444 ∨ v 212 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b80 : ¬ v 80 := u11x0 (d5819 v h) (neg2 b94) (neg2 b86) b444 b292 b340 b336 b288 b443 b19 b27
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b17 : v 17 := u14x0 (d5817 v h) b327 b279 b280 b328 b71 b70 (neg2 b86) b373 b324 b276 b67 b372 b1
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d5833 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b102 : ¬ v 102 := u11x0 (d5829 v h) (neg2 b101) (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b444 : ¬ v 444 := u14x0 (d5830 v h) b259 b254 b244 (neg2 b62) b241 b251 b209 b21 (neg2 b6) b27 b10 (neg2 b8) (neg2 b3)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b212 : ¬ v 212 := u17x0 (d5806 v h) b259 b254 b255 b250 b67 b170 b251 b173 b21 (neg2 b18) (neg2 b6) b27 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b88 : ¬ v 88 := u12x0 (d5831 v h) b35 (neg2 b95) b444 b292 b340 b336 b288 b170 b173 b443 b19
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b86 : ¬ v 86 := u18x0 (d5832 v h) (neg2 b14) b279 b327 b70 b71 (neg2 b94) b444 b212 (neg2 b101) (neg2 b78) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  exact u23x23 (d5826 v h) (neg2 b94) b213 b211 b289 b337 b256 b221 (neg2 b136) (neg2 b17) b444 b292 b340 b286 b334 (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5834 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 476 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b62 : v 62 := u8x0 (d5808 v h) (neg2 b78) b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b101 : v 101 := u11x0 (d5814 v h) (neg2 b78) b476 b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b102 : ¬ v 102 := u11x0 (d5829 v h) (neg2 b101) (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b212 : ¬ v 212 := u17x0 (d5806 v h) b259 b254 b255 b250 b67 b170 b251 b173 b21 (neg2 b18) (neg2 b6) b27 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b444 : ¬ v 444 := u14x0 (d5830 v h) b259 b254 b244 (neg2 b62) b241 b251 b209 b21 (neg2 b6) b27 b10 (neg2 b8) (neg2 b3)
  have b94 : ¬ v 94 := u11x0 (d5833 v h) (neg2 b101) (neg2 b78) b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b136 : v 136 := u5x3 (d5568 v h) (neg2 b207) b139 b135 b26
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  exact u19x19 (d5827 v h) (neg2 b214) (neg2 b207) b223 b213 b289 b337 b256 b221 (neg2 b136) (neg2 b17) b444 (neg2 b62) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5835 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 31 ∨ ¬ v 13 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b341 : v 341 := u7x1 (d5449 v h) (neg2 b58) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  exact u9x9 (d5479 v h) (neg2 b58) b483 b375 b31 (neg2 b13) b62 b7 b26 (neg2 b2)

theorem d5836 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 612 ∨ v 320 ∨ v 368 ∨ ¬ v 80 ∨ ¬ v 102 ∨ ¬ v 94 ∨ v 366 ∨ v 318 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3424 (neg2 b80)
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  exact u11x11 (d5088 v h) b32 b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318

theorem d5837 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 344 ∨ v 296 ∨ v 475 ∨ ¬ v 102 ∨ ¬ v 94 ∨ v 342 ∨ v 294 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d5838 (v : Nat → Prop) (h : Inputs v) : v 346 ∨ ¬ v 244 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 344 ∨ v 296 ∨ v 483 ∨ v 475 ∨ v 484 ∨ ¬ v 94 ∨ v 342 ∨ v 294 ∨ v 476 ∨ v 26 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : ¬ v 346 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b298 : v 298 := u12x3 (d5231 v h) b28 b343 b295 b346 b476 b342 b294 (neg2 b94) b296 b344 b475
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  exact u2x2 h.g28.c2467 (neg2 b485) b42

theorem d5839 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 30 ∨ v 169 ∨ ¬ v 13 ∨ v 165 ∨ v 166 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53)
  have b168 : v 168 := u9x5 (d5731 v h) (neg2 b53) (neg2 b30) b165 b166 b169 (neg2 b29) (neg2 b9) (neg2 b2)
  exact u2x2 h.g10.c860 (neg2 b168) b55

theorem d5840 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 53 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 344 ∨ v 296 ∨ v 483 ∨ v 475 ∨ v 484 ∨ ¬ v 94 ∨ v 342 ∨ v 294 ∨ v 476 ∨ v 26 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b346 : v 346 := u17x0 (d5838 v h) (neg2 b244) b295 b343 b28 b344 b296 b483 b475 b484 (neg2 b94) b342 b294 b476 b26 (neg2 b9) (neg2 b2)
  have b104 : ¬ v 104 := u3x1 h.g13.c1194 (neg2 b244) b53
  exact u2x2 h.g20.c1833 (neg2 b346) b104

theorem d5841 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ ¬ v 80 ∨ v 193 ∨ ¬ v 373 ∨ v 344 ∨ v 296 ∨ v 483 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 475 ∨ v 258 ∨ ¬ v 13 ∨ ¬ v 102 ∨ v 484 ∨ ¬ v 94 ∨ v 227 ∨ v 302 ∨ v 350 ∨ v 257 ∨ v 165 ∨ v 225 ∨ v 190 ∨ v 150 ∨ v 242 ∨ v 241 ∨ v 255 ∨ v 191 ∨ v 366 ∨ v 342 ∨ v 318 ∨ v 294 ∨ v 229 ∨ v 348 ∨ v 300 ∨ v 240 ∨ v 166 ∨ v 151 ∨ v 476 ∨ v 21 ∨ v 508 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b99 : ¬ v 99 := u2x1 h.g14.c1220 (neg2 b254)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b256 : v 256 := u6x2 h.g14.c1236 b21 b255 b257 b258 b259
  have b81 : v 81 := u2x1 h.g14.c1225 (neg2 b256)
  have b226 : ¬ v 226 := u2x0 h.g12.c1102 (neg2 b81)
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b32 : v 32 := u9x0 (d5836 v h) b612 b320 b368 (neg2 b80) (neg2 b102) (neg2 b94) b366 b318
  have b28 : ¬ v 28 := u4x2 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b32)
  have b343 : ¬ v 343 := u3x0 h.g20.c1816 (neg2 b80) b28
  have b295 : ¬ v 295 := u3x0 h.g16.c1444 (neg2 b80) b28
  have b53 : ¬ v 53 := u9x0 (d5839 v h) (neg2 b30) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b244 : ¬ v 244 := u17x0 (d5840 v h) b53 b295 b343 b28 b344 b296 b483 b475 b484 (neg2 b94) b342 b294 b476 b26 (neg2 b9) (neg2 b2)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5842 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 344 ∨ v 296 ∨ v 483 ∨ v 475 ∨ ¬ v 13 ∨ v 484 ∨ ¬ v 94 ∨ v 165 ∨ v 185 ∨ v 186 ∨ v 342 ∨ v 294 ∨ v 166 ∨ v 476 ∨ v 21 ∨ v 27 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b53 : v 53 := u17x1 (d5840 v h) (neg2 b244) b295 b343 b28 b344 b296 b483 b475 b484 (neg2 b94) b342 b294 b476 b26 (neg2 b9) (neg2 b2)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b30 : ¬ v 30 := u9x1 (d5839 v h) (neg2 b53) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d5843 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 81 ∨ ¬ v 80 ∨ ¬ v 59 ∨ v 344 ∨ v 296 ∨ v 483 ∨ ¬ v 84 ∨ v 475 ∨ ¬ v 13 ∨ ¬ v 102 ∨ v 484 ∨ ¬ v 94 ∨ v 165 ∨ v 185 ∨ v 242 ∨ v 241 ∨ v 186 ∨ v 366 ∨ v 342 ∨ v 318 ∨ v 294 ∨ v 240 ∨ v 166 ∨ v 476 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b32 : v 32 := u9x0 (d5836 v h) b612 b320 b368 (neg2 b80) (neg2 b102) (neg2 b94) b366 b318
  have b28 : ¬ v 28 := u4x2 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b32)
  have b343 : ¬ v 343 := u3x0 h.g20.c1816 (neg2 b80) b28
  have b295 : ¬ v 295 := u3x0 h.g16.c1444 (neg2 b80) b28
  have b36 : v 36 := u12x0 (d5837 v h) b295 b343 b28 b344 b296 b475 (neg2 b102) (neg2 b94) b342 b294 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36)
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b244 : ¬ v 244 := u24x0 (d5842 v h) b295 b343 b28 b344 b296 b483 b475 (neg2 b13) b484 (neg2 b94) b165 b185 b186 b342 b294 b166 b476 b21 b27 (neg2 b29) b10 (neg2 b9) (neg2 b2)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  exact u6x6 (d4474 v h) b33 (neg2 b371) b614 b613 (neg2 b59) (neg2 b102)

theorem d5844 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 20 ∨ v 579 ∨ v 23 ∨ ¬ v 13 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 165 ∨ v 195 ∨ v 150 ∨ v 220 ∨ v 196 ∨ v 360 ∨ v 312 ∨ v 224 ∨ v 78 ∨ v 21 ∨ ¬ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b221 : v 221 := u6x2 h.g12.c1098 b20 b220 b222 b223 b224
  have b80 : v 80 := u2x1 h.g12.c1087 (neg2 b221)
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b53 : ¬ v 53 := u9x0 (d5839 v h) (neg2 b30) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b104 : ¬ v 104 := u3x1 h.g13.c1194 (neg2 b244) b53
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b316 : v 316 := u14x1 (d5090 v h) b23 b364 b360 b312 b224 (neg2 b94) b220 b361 b313 b579 (neg2 b86) b222 b20
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b197 : v 197 := u8x1 (d4735 v h) (neg2 b45) b195 (neg2 b13) b199 b196 (neg2 b5) (neg2 b9)
  exact u2x2 h.g11.c981 (neg2 b197) b46

theorem d5845 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 95 ∨ v 368 ∨ v 320 ∨ v 16 ∨ ¬ v 81 ∨ ¬ v 102 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  exact u9x9 (d4979 v h) (neg2 b72) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16

theorem d5846 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 102 ∨ v 62 ∨ ¬ v 208 ∨ ¬ v 172 ∨ ¬ v 444 ∨ v 101 ∨ v 78 ∨ v 476 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b302 : ¬ v 302 := u3x0 h.g17.c1495 (neg2 b86) b21
  have b350 : ¬ v 350 := u3x0 h.g21.c1867 (neg2 b86) b21
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b348 : ¬ v 348 := u3x0 h.g21.c1851 (neg2 b72) b10
  have b300 : ¬ v 300 := u3x0 h.g17.c1479 (neg2 b72) b10
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b65 : ¬ v 65 := u3x1 h.g24.c2180 (neg2 b412) b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b579 : ¬ v 579 := u8x0 (d5602 v h) b223 b224 (neg2 b86) (neg2 b137) b26 (neg2 b8) (neg2 b3)
  have b475 : ¬ v 475 := u3x0 h.g27.c2423 (neg2 b381) b31
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b376 : v 376 := u9x0 (d5574 v h) b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b221 : v 221 := u6x2 h.g12.c1098 b20 b220 b222 b223 b224
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b80 : v 80 := u2x1 h.g12.c1087 (neg2 b221)
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b254 : ¬ v 254 := u46x0 (d5841 v h) (neg2 b80) b193 (neg2 b373) b344 b296 b483 (neg2 b17) (neg2 b84) b475 b258 (neg2 b13) (neg2 b102) b484 (neg2 b94) b227 b302 b350 b257 b165 b225 b190 b150 b242 b241 b255 b191 b366 b342 b318 b294 b229 b348 b300 b240 b166 b151 b476 b21 b508 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b16 : ¬ v 16 := u32x0 (d5843 v h) (neg2 b81) (neg2 b80) (neg2 b59) b344 b296 b483 (neg2 b84) b475 (neg2 b13) (neg2 b102) b484 (neg2 b94) b165 b185 b242 b241 b186 b366 b342 b318 b294 b240 b166 b476 b21 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b32 : v 32 := u9x0 (d5836 v h) b612 b320 b368 (neg2 b80) (neg2 b102) (neg2 b94) b366 b318
  have b244 : ¬ v 244 := u22x0 (d5844 v h) b20 b579 b23 (neg2 b13) (neg2 b94) (neg2 b86) b165 b195 b150 b220 b196 b360 b312 b224 b78 b21 (neg2 b29) b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b40 : v 40 := u8x0 (d5845 v h) (neg2 b95) b368 b320 b16 (neg2 b81) (neg2 b102) (neg2 b72)
  have b37 : ¬ v 37 := u4x2 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b40)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5847 (v : Nat → Prop) (h : Inputs v) : v 213 ∨ v 62 ∨ v 484 ∨ v 212 ∨ v 210 ∨ v 488 ∨ v 214 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : ¬ v 213 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b341 : v 341 := u10x0 (d5450 v h) b212 b214 b62 b26 b27 b213 b7 (neg2 b5) (neg2 b2)
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d5848 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 361 ∨ v 313 ∨ ¬ v 373 ∨ ¬ v 36 ∨ ¬ v 84 ∨ ¬ v 81 ∨ ¬ v 95 ∨ v 579 ∨ v 23 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 580 ∨ v 366 ∨ v 360 ∨ v 318 ∨ v 312 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b619 : ¬ v 619 := u2x0 h.g39.c3508 (neg2 b81)
  have b615 : ¬ v 615 := u2x0 h.g39.c3466 (neg2 b81)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36)
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5849 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 620 ∨ v 616 ∨ v 368 ∨ v 320 ∨ v 344 ∨ v 296 ∨ ¬ v 81 ∨ ¬ v 95 ∨ v 475 ∨ ¬ v 94 ∨ v 366 ∨ v 342 ∨ v 318 ∨ v 294 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b619 : ¬ v 619 := u2x0 h.g39.c3508 (neg2 b81)
  have b615 : ¬ v 615 := u2x0 h.g39.c3466 (neg2 b81)
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d5850 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 295 ∨ v 343 ∨ v 28 ∨ v 344 ∨ v 296 ∨ v 475 ∨ ¬ v 94 ∨ v 342 ∨ v 294 ∨ v 476 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d5851 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 361 ∨ v 313 ∨ v 579 ∨ v 23 ∨ v 14 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 580 ∨ v 360 ∨ v 312 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b316 : ¬ v 316 := u3x0 h.g18.c1600 (neg2 b99) b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1972 (neg2 b99) b14
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5852 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 32 ∨ ¬ v 30 ∨ v 620 ∨ v 616 ∨ v 368 ∨ v 320 ∨ ¬ v 80 ∨ v 33 ∨ v 344 ∨ v 296 ∨ ¬ v 81 ∨ ¬ v 95 ∨ v 475 ∨ v 121 ∨ v 123 ∨ ¬ v 94 ∨ v 120 ∨ v 366 ∨ v 342 ∨ v 318 ∨ v 294 ∨ v 476 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b343 : ¬ v 343 := u3x0 h.g20.c1816 (neg2 b80) b28
  have b295 : ¬ v 295 := u3x0 h.g16.c1444 (neg2 b80) b28
  have b40 : v 40 := u19x0 (d5849 v h) b295 b343 b28 b620 b616 b368 b320 b344 b296 (neg2 b81) (neg2 b95) b475 (neg2 b94) b366 b342 b318 b294 b476
  have b98 : ¬ v 98 := u12x0 (d5850 v h) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b476 b7
  have b38 : ¬ v 38 := u4x2 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b40)
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 h.g8.c698 b33 b120 b121 b122 b123 b124

theorem d5853 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 30 ∨ v 620 ∨ v 616 ∨ v 368 ∨ v 320 ∨ ¬ v 80 ∨ v 33 ∨ v 344 ∨ v 296 ∨ ¬ v 36 ∨ ¬ v 81 ∨ ¬ v 95 ∨ v 475 ∨ v 121 ∨ v 123 ∨ ¬ v 94 ∨ v 120 ∨ v 366 ∨ v 342 ∨ v 318 ∨ v 294 ∨ v 476 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b28 : v 28 := u24x0 (d5852 v h) (neg2 b32) (neg2 b30) b620 b616 b368 b320 (neg2 b80) b33 b344 b296 (neg2 b81) (neg2 b95) b475 b121 b123 (neg2 b94) b120 b366 b342 b318 b294 b476 b7
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 h.g8.c698 b33 b120 b121 b122 b123 b124

theorem d5854 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 208 ∨ ¬ v 172 ∨ ¬ v 444 ∨ v 101 ∨ v 78 ∨ v 476 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b213 : v 213 := u13x0 (d5847 v h) b62 b484 b212 b210 b488 b214 b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b102 : ¬ v 102 := u16x1 (d5846 v h) (neg2 b13) b62 (neg2 b208) (neg2 b172) (neg2 b444) b101 b78 b476 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b65 : ¬ v 65 := u3x1 h.g24.c2180 (neg2 b412) b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b579 : ¬ v 579 := u8x0 (d5602 v h) b223 b224 (neg2 b86) (neg2 b137) b26 (neg2 b8) (neg2 b3)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b475 : ¬ v 475 := u3x0 h.g27.c2423 (neg2 b381) b31
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b615 : ¬ v 615 := u2x0 h.g39.c3466 (neg2 b81)
  have b619 : ¬ v 619 := u2x0 h.g39.c3508 (neg2 b81)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b221 : v 221 := u6x2 h.g12.c1098 b20 b220 b222 b223 b224
  have b80 : v 80 := u2x1 h.g12.c1087 (neg2 b221)
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b16 : ¬ v 16 := u20x0 (d5848 v h) b361 b313 (neg2 b373) (neg2 b36) (neg2 b84) (neg2 b81) (neg2 b95) b579 b23 (neg2 b94) (neg2 b86) b580 b366 b360 b318 b312 (neg2 b6) (neg2 b8) (neg2 b5)
  have b66 : ¬ v 66 := u3x1 h.g24.c2181 (neg2 b412) b16
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b99 : ¬ v 99 := u11x0 (d5851 v h) b361 b313 b579 b23 b14 (neg2 b94) (neg2 b86) b580 b360 b312
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b53 : ¬ v 53 := u9x0 (d5839 v h) (neg2 b30) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b97 : ¬ v 97 := u3x1 h.g13.c1187 (neg2 b243) b53
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b32 : ¬ v 32 := u24x0 (d5853 v h) (neg2 b30) b620 b616 b368 b320 (neg2 b80) b33 b344 b296 (neg2 b36) (neg2 b81) (neg2 b95) b475 b121 b123 (neg2 b94) b120 b366 b342 b318 b294 b476 b7
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  exact u14x14 (d5090 v h) b23 b316 b364 b360 b312 b224 (neg2 b94) b220 b361 b313 b579 (neg2 b86) b222 b20

theorem d5855 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ ¬ v 25 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 86 ∨ ¬ v 444 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b612 : v 612 := u11x3 (d5088 v h) b32 b368 b320 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d5856 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 23 ∨ ¬ v 13 ∨ v 579 ∨ ¬ v 68 ∨ ¬ v 20 ∨ v 373 ∨ v 544 ∨ ¬ v 85 ∨ v 227 ∨ ¬ v 208 ∨ ¬ v 86 ∨ v 241 ∨ ¬ v 444 ∨ v 229 ∨ v 78 ∨ v 543 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b25 : v 25 := u5x1 (d4869 v h) b373 b31 (neg2 b94) (neg2 b80)
  have b99 : ¬ v 99 := u11x0 (d5851 v h) b361 b313 b579 b23 b14 (neg2 b94) (neg2 b86) b580 b360 b312
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b25) (neg2 b30)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b254 : ¬ v 254 := u11x0 (d5855 v h) (neg2 b25) (neg2 b58) (neg2 b20) (neg2 b94) (neg2 b86) (neg2 b444) (neg2 b6) (neg2 b8) (neg2 b5) (neg2 b3)
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b226 : ¬ v 226 := u2x0 h.g12.c1102 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b309 : ¬ v 309 := u3x0 h.g17.c1547 (neg2 b92) b12
  have b357 : ¬ v 357 := u3x0 h.g21.c1919 (neg2 b92) b12
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u5x5 h.g31.c2702 (neg2 b85) b543 b544 b545 b546

theorem d5857 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 483 ∨ v 487 ∨ v 484 ∨ v 488 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inl z))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d5858 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 101 ∨ v 476 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b78 : ¬ v 78 := u10x0 (d5834 v h) b476 b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b62 : v 62 := u14x0 (d5854 v h) (neg2 b208) (neg2 b172) (neg2 b444) b101 b78 b476 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b80 : ¬ v 80 := u23x0 (d5856 v h) b23 (neg2 b13) b579 (neg2 b68) (neg2 b20) b373 b544 (neg2 b85) b227 (neg2 b208) (neg2 b86) b241 (neg2 b444) b229 b78 b543 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b51 : ¬ v 51 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b52)
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b299 : ¬ v 299 := u3x1 h.g32.c2773 (neg2 b549) b21
  have b521 : v 521 := u5x3 h.g30.c2608 b35 b519 b520 b522
  exact u2x2 h.g30.c2602 (neg2 b521) b299

theorem d5859 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 86 ∨ v 336 ∨ v 288 ∨ v 361 ∨ v 313 ∨ v 360 ∨ v 312 ∨ v 23 ∨ ¬ v 13 ∨ v 337 ∨ v 289 ∨ v 580 ∨ v 579 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ v 444 ∨ v 443 ∨ v 19 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5860 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 20 ∨ ¬ v 86 ∨ v 548 ∨ v 444 ∨ v 547 ∨ v 443 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b549 : ¬ v 549 := u3x0 h.g32.c2772 (neg2 b293) b20
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d5861 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 360 ∨ v 312 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 240 ∨ v 250 ∨ v 136 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b242 : ¬ v 242 := u2x1 h.g42.c3927 (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g42.c3926 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b102 : ¬ v 102 := u21x0 (d5859 v h) (neg2 b86) b336 b288 b361 b313 b360 b312 b23 (neg2 b13) b337 b289 b580 b579 b339 b291 (neg2 b94) b444 b443 b19 (neg2 b5)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b293 : ¬ v 293 := u8x0 (d5860 v h) b20 (neg2 b86) b548 b444 b547 b443 b19
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b484 : v 484 := u9x3 (d5857 v h) b293 b483 b487 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b62 : v 62 := u2x1 h.g28.c2463 (neg2 b484)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  exact u8x8 (d5435 v h) (neg2 b341) (neg2 b84) b391 (neg2 b371) b540 b392 b1 b7

theorem d5862 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 102 ∨ ¬ v 86 ∨ v 361 ∨ v 313 ∨ v 360 ∨ v 312 ∨ v 23 ∨ ¬ v 13 ∨ v 337 ∨ v 289 ∨ v 580 ∨ v 579 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ v 444 ∨ v 443 ∨ v 19 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  exact u21x21 (d5859 v h) (neg2 b102) (neg2 b86) b336 b288 b361 b313 b360 b312 b23 (neg2 b13) b337 b289 b580 b579 b339 b291 (neg2 b94) b444 b443 b19 (neg2 b5)

theorem d5865 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 548 ∨ ¬ v 86 ∨ v 448 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ v 444 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b20 : v 20 := u8x1 (d5860 v h) (neg2 b293) (neg2 b86) b548 b444 b547 b443 b19
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b73 : ¬ v 73 := u3x1 h.g7.c609 (neg2 b67) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b170 : ¬ v 170 := u2x0 h.g10.c875 b73
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b287 : ¬ v 287 := u7x1 (d4838 v h) (neg2 b79) b171 b19 b550 b578 b170
  exact u2x2 h.g26.c2328 (neg2 b449) b287

theorem d5866 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 86 ∨ v 448 ∨ v 360 ∨ v 312 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b64 : ¬ v 64 := u20x0 (d5862 v h) (neg2 b102) (neg2 b86) b361 b313 b360 b312 b23 (neg2 b13) b337 b289 b580 b579 b339 b291 (neg2 b94) b444 b443 b19 (neg2 b5)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b62 : v 62 := u15x0 (d5865 v h) b548 (neg2 b86) b448 (neg2 b13) (neg2 b80) (neg2 b208) b444 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  exact u21x21 (d5859 v h) (neg2 b102) (neg2 b86) b336 b288 b361 b313 b360 b312 b23 (neg2 b13) b337 b289 b580 b579 b339 b291 (neg2 b94) b444 b443 b19 (neg2 b5)

theorem d5867 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 169 ∨ v 154 ∨ ¬ v 86 ∨ v 460 ∨ v 456 ∨ v 448 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ v 153 ∨ v 444 ∨ v 78 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b548 : v 548 := u15x1 (d5865 v h) b62 (neg2 b86) b448 (neg2 b13) (neg2 b80) (neg2 b208) b444 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b77 : v 77 := u2x0 h.g18.c1657 (neg2 b64)
  have b69 : v 69 := u5x1 (d4765 v h) b68 b171 (neg2 b208) (neg2 b64)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b53 : ¬ v 53 := u9x0 (d5839 v h) (neg2 b30) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u2x2 h.g28.c2477 (neg2 b489) (neg2 b287)

theorem d5868 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 460 ∨ v 456 ∨ v 448 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 78 ∨ v 476 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inl z))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b242 : ¬ v 242 := u2x1 h.g42.c3927 (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g42.c3926 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b166 : ¬ v 166 := u2x0 h.g9.c853 b78
  have b161 : ¬ v 161 := u2x0 h.g9.c839 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b99 : ¬ v 99 := u11x0 (d5851 v h) b361 b313 b579 b23 b14 (neg2 b94) (neg2 b86) b580 b360 b312
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b102 : ¬ v 102 := u17x0 (d5866 v h) (neg2 b86) b448 b360 b312 (neg2 b13) (neg2 b80) (neg2 b208) (neg2 b94) b444 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b60 : ¬ v 60 := u16x0 (d5739 v h) b460 b21 b166 b161 b151 b169 b164 b154 b168 b163 b153 b459 (neg2 b29) (neg2 b9) (neg2 b2)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b62 : v 62 := u20x0 (d5867 v h) b169 b154 (neg2 b86) b460 b456 b448 (neg2 b13) (neg2 b80) (neg2 b208) b153 b444 b78 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b165 : ¬ v 165 := u2x0 h.g9.c852 (neg2 b77)
  have b256 : v 256 := u6x2 h.g14.c1236 b21 b255 b257 b258 b259
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b81 : v 81 := u2x1 h.g14.c1225 (neg2 b256)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b53 : ¬ v 53 := u9x0 (d5839 v h) (neg2 b30) b169 (neg2 b13) b165 b166 (neg2 b29) (neg2 b9) (neg2 b2)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b341 : ¬ v 341 := u8x0 (d5435 v h) (neg2 b84) b391 (neg2 b371) b540 b392 b1 b7
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5869 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 80 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b59 : ¬ v 59 := u2x1 h.g10.c876 (neg2 b170)
  have b62 : ¬ v 62 := u2x1 h.g10.c879 (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b341 : v 341 := u7x0 (d5446 v h) (neg2 b135) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  exact u5x5 h.g23.c2104 b7 b391 b392 b393 b394

theorem d5870 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 78 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u7x0 (d5869 v h) (neg2 b80) b7 b26 b27 (neg2 b5) (neg2 b2)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b61 : ¬ v 61 := u20x0 (d5861 v h) b360 b312 (neg2 b13) (neg2 b80) (neg2 b208) (neg2 b94) b444 b240 b250 b136 b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  exact u18x18 (d5868 v h) (neg2 b86) b460 b456 b448 (neg2 b13) (neg2 b80) (neg2 b208) (neg2 b94) b444 b78 b476 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5872 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 213 ∨ v 212 ∨ v 391 ∨ v 487 ∨ v 483 ∨ v 595 ∨ v 567 ∨ v 539 ∨ v 214 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b341 : v 341 := u10x0 (d5450 v h) b212 b214 b62 b26 b27 b213 b7 (neg2 b5) (neg2 b2)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  exact u11x11 (d5556 v h) (neg2 b293) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7

theorem d5873 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 214 ∨ v 78 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b567 : ¬ v 567 := u2x0 h.g34.c2963 (neg2 b80)
  have b595 : ¬ v 595 := u2x0 h.g37.c3260 (neg2 b80)
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b170 : ¬ v 170 := u7x0 (d5869 v h) (neg2 b80) b7 b26 b27 (neg2 b5) (neg2 b2)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b13 : ¬ v 13 := u15x0 (d5870 v h) (neg2 b80) (neg2 b208) (neg2 b94) b444 b78 b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b62 : v 62 := u16x0 (d5872 v h) b213 b212 b391 b487 b483 b595 b567 b539 b214 b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b341 : ¬ v 341 := u8x1 (d5608 v h) (neg2 b211) (neg2 b137) b540 b392 b67 b1 b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  exact u8x8 (d5860 v h) (neg2 b293) b20 (neg2 b86) b548 b444 b547 b443 b19

theorem d5874 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 68 ∨ v 223 ∨ v 222 ∨ ¬ v 86 ∨ ¬ v 137 ∨ v 221 ∨ v 224 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5875 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 293 ∨ v 223 ∨ v 222 ∨ ¬ v 86 ∨ v 221 ∨ v 444 ∨ v 224 ∨ v 547 ∨ v 443 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b548 : v 548 := u8x3 (d5860 v h) (neg2 b293) b20 (neg2 b86) b444 b547 b443 b19
  have b220 : v 220 := u6x1 h.g12.c1098 b20 b221 b222 b223 b224
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b73 : ¬ v 73 := u2x1 h.g12.c1086 (neg2 b220)
  exact u2x2 h.g10.c871 b73 (neg2 b64)

theorem d5876 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 13 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 171 ∨ v 170 ∨ v 221 ∨ v 70 ∨ v 71 ∨ v 444 ∨ v 224 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b376 : v 376 := u9x0 (d5574 v h) b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b61 : ¬ v 61 := u10x0 (d5874 v h) b68 b223 b222 (neg2 b86) (neg2 b137) b221 b224 (neg2 b8) (neg2 b3)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b20 : v 20 := u11x0 (d5875 v h) (neg2 b293) b223 b222 (neg2 b86) b221 b444 b224 b547 b443 b19
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b59 : ¬ v 59 := u3x1 (d4710 v h) (neg2 b172) b17
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b73 : ¬ v 73 := u3x1 h.g7.c609 (neg2 b67) b17
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b287 : ¬ v 287 := u7x1 (d4838 v h) (neg2 b79) b171 b19 b550 b578 b170
  exact u2x2 h.g26.c2328 (neg2 b449) b287

theorem d5877 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 68 ∨ v 253 ∨ v 252 ∨ ¬ v 208 ∨ ¬ v 72 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3927 (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g42.c3926 (neg2 b208)
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d5878 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 171 ∨ v 336 ∨ v 288 ∨ v 170 ∨ v 226 ∨ v 221 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 229 ∨ v 224 ∨ ¬ v 72 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b62 : v 62 := u18x0 (d5876 v h) (neg2 b13) (neg2 b172) (neg2 b137) b171 b170 b221 b70 b71 b444 b224 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b102 : v 102 := u9x0 (d5877 v h) (neg2 b68) b253 b252 (neg2 b208) (neg2 b72) b10 (neg2 b8) (neg2 b3)
  have b251 : v 251 := u28x18 (d5812 v h) (neg2 b13) b35 (neg2 b102) b252 b339 b291 b71 b70 (neg2 b86) b444 b224 b255 b220 b250 b336 b288 b67 (neg2 b377) b443 (neg2 b18) b508 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d5879 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 94 ∨ v 444 ∨ v 229 ∨ v 224 ∨ v 214 ∨ v 78 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b80 : ¬ v 80 := u15x0 (d5873 v h) (neg2 b208) (neg2 b94) b444 b214 b78 b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b170 : ¬ v 170 := u3x0 h.g10.c886 (neg2 b74) b27
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b13 : ¬ v 13 := u22x0 (d5878 v h) (neg2 b172) (neg2 b137) b171 b336 b288 b170 b226 b221 (neg2 b208) (neg2 b94) b444 b229 b224 (neg2 b72) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b58 : v 58 := u2x1 h.g6.c589 b57
  have b62 : ¬ v 62 := u2x1 h.g7.c593 b57
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b374 : v 374 := u11x2 (d5783 v h) b62 b373 b214 b212 b213 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  exact u3x3 h.g23.c2059 (neg2 b374) (neg2 b293) b7

theorem d5880 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 208 ∨ v 209 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b170 : ¬ v 170 := u7x0 (d5869 v h) (neg2 b80) b7 b26 b27 (neg2 b5) (neg2 b2)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5881 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 136 ∨ v 209 ∨ v 7 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b80 : ¬ v 80 := u8x0 (d5880 v h) b208 b209 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b170 : ¬ v 170 := u3x0 h.g10.c886 (neg2 b74) b27
  have b171 : ¬ v 171 := u3x0 (d5671 v h) b136 b135
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : v 205 := u5x0 h.g11.c1012 b206 b207 b208 b209
  exact u2x2 h.g41.c3837 (neg2 b172) (neg2 b205)

theorem d5882 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 476 ∨ v 209 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b78 : ¬ v 78 := u10x0 (d5834 v h) b476 b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u8x0 (d5881 v h) b136 b209 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b444 : ¬ v 444 := u11x0 (d5858 v h) b101 b476 b209 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u16x16 (d5879 v h) (neg2 b208) (neg2 b94) b444 b229 b224 b214 b78 b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5883 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 86 ∨ v 580 ∨ v 360 ∨ v 312 ∨ ¬ v 101 ∨ ¬ v 94 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5884 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 80 ∨ ¬ v 85 ∨ v 608 ∨ v 366 ∨ v 318 ∨ ¬ v 101 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3383 (neg2 b80)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d5885 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 484 ∨ ¬ v 172 ∨ ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 101 ∨ ¬ v 94 ∨ ¬ v 18 ∨ v 1 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b13 : ¬ v 13 := u12x0 (d5883 v h) (neg2 b80) (neg2 b86) b580 b360 b312 (neg2 b101) (neg2 b94) (neg2 b18) (neg2 b29) (neg2 b9) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b15 : ¬ v 15 := u12x0 (d5884 v h) (neg2 b80) (neg2 b85) b608 b366 b318 (neg2 b101) (neg2 b94) (neg2 b6) (neg2 b29) (neg2 b9) (neg2 b5)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b62 : v 62 := u13x1 (d5847 v h) b213 b484 b212 b210 b488 b214 b1 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u4x0 h.g40.c3603 (neg2 b172) (neg2 b375) (neg2 b444)
  exact u4x4 (d4331 v h) (neg2 b137) b69 b68 b67

theorem d5886 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 23 ∨ ¬ v 13 ∨ v 221 ∨ v 484 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 94 ∨ v 250 ∨ v 476 ∨ v 547 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b58 : ¬ v 58 := u9x0 (d5835 v h) b31 (neg2 b13) b62 b7 b26 b27 (neg2 b5) (neg2 b2)
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b224 : v 224 := u10x7 (d5874 v h) (neg2 b61) b68 b223 b222 (neg2 b86) (neg2 b137) b221 (neg2 b8) (neg2 b3)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b579 : ¬ v 579 := u2x0 h.g35.c3087 (neg2 b81)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b549 : ¬ v 549 := u3x0 h.g32.c2772 (neg2 b293) b20
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b341 : ¬ v 341 := u3x1 h.g31.c2698 (neg2 b542) b7
  have b359 : ¬ v 359 := u3x1 h.g32.c2782 (neg2 b550) b23
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d5887 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 226 ∨ v 221 ∨ ¬ v 172 ∨ ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 208 ∨ ¬ v 72 ∨ v 476 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b65 : ¬ v 65 := u3x1 h.g24.c2180 (neg2 b412) b14
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b475 : ¬ v 475 := u3x0 h.g27.c2423 (neg2 b381) b31
  have b62 : v 62 := u20x0 (d5886 v h) b475 b23 (neg2 b13) b221 b484 (neg2 b172) (neg2 b137) b548 (neg2 b444) (neg2 b94) b250 b476 b547 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b102 : v 102 := u9x0 (d5877 v h) (neg2 b68) b253 b252 (neg2 b208) (neg2 b72) b10 (neg2 b8) (neg2 b3)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b35 : ¬ v 35 := u9x0 (d5660 v h) b227 (neg2 b13) b226 b229 b225 (neg2 b6) (neg2 b8) (neg2 b5)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b51 : ¬ v 51 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b52)
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b299 : ¬ v 299 := u3x1 h.g32.c2773 (neg2 b549) b21
  have b521 : v 521 := u5x3 h.g30.c2608 b35 b519 b520 b522
  exact u2x2 h.g30.c2602 (neg2 b521) b299

theorem d5888 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 378 ∨ v 475 ∨ v 254 ∨ v 24 ∨ v 32 ∨ v 221 ∨ v 484 ∨ v 222 ∨ v 252 ∨ ¬ v 172 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 101 ∨ v 250 ∨ v 476 ∨ v 547 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b251 : v 251 := u6x2 h.g14.c1222 b10 b250 b252 b253 b254
  have b81 : v 81 := u2x1 h.g14.c1211 (neg2 b251)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b607 : ¬ v 607 := u2x0 h.g38.c3384 (neg2 b81)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b549 : ¬ v 549 := u3x0 h.g32.c2772 (neg2 b293) b20
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b341 : ¬ v 341 := u3x1 h.g31.c2698 (neg2 b542) b7
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  exact u2x2 h.g38.c3403 (neg2 b609) b317

theorem d5889 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 254 ∨ v 24 ∨ v 32 ∨ v 221 ∨ v 484 ∨ v 222 ∨ v 252 ∨ ¬ v 172 ∨ v 548 ∨ ¬ v 444 ∨ v 70 ∨ ¬ v 101 ∨ v 71 ∨ v 250 ∨ v 476 ∨ v 547 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b69 : ¬ v 69 := u23x0 (d5888 v h) (neg2 b378) b475 b254 b24 b32 b221 b484 b222 b252 (neg2 b172) b548 (neg2 b444) (neg2 b101) b250 b476 b547 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b341 : v 341 := u7x1 (d5449 v h) (neg2 b58) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  exact u11x11 (d5556 v h) (neg2 b293) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7

theorem d5890 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 101 ∨ ¬ v 208 ∨ v 136 ∨ ¬ v 72 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b488 : ¬ v 488 := u2x0 h.g28.c2475 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b112 : ¬ v 112 := u2x0 h.g7.c662 (neg2 b86)
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b80 : ¬ v 80 := u15x0 (d5885 v h) b484 (neg2 b172) (neg2 b137) (neg2 b444) (neg2 b101) (neg2 b94) (neg2 b18) b1 (neg2 b6) b7 (neg2 b29) (neg2 b9) (neg2 b5) (neg2 b2)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b13 : ¬ v 13 := u16x0 (d5887 v h) b226 b221 (neg2 b172) (neg2 b137) (neg2 b444) (neg2 b208) (neg2 b72) b476 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b98 : ¬ v 98 := u2x1 h.g12.c1068 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : ¬ v 66 := u3x1 h.g24.c2181 (neg2 b412) b16
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x0 h.g27.c2424 (neg2 b382) b32
  have b62 : v 62 := u24x0 (d5889 v h) b475 b254 b24 b32 b221 b484 b222 b252 (neg2 b172) b548 (neg2 b444) b70 (neg2 b101) b71 b250 b476 b547 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b111 : v 111 := u6x2 h.g7.c670 b17 b110 b112 b113 b114
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c659 (neg2 b111)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b293 : v 293 := u9x0 (d5857 v h) b483 b487 b484 b488 b26 b27 (neg2 b5) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d5891 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 101 ∨ ¬ v 208 ∨ v 78 ∨ v 476 ∨ v 173 ∨ v 63 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b444 : ¬ v 444 := u14x0 (d5890 v h) (neg2 b101) (neg2 b208) b136 (neg2 b72) b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b18 : v 18 := u8x0 (d5796 v h) b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u7x0 (d5764 v h) b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u6x0 (d5721 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b607 : ¬ v 607 := u2x0 h.g38.c3383 (neg2 b80)
  have b608 : ¬ v 608 := u2x0 h.g38.c3395 (neg2 b80)
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b170 : ¬ v 170 := u7x0 (d5869 v h) (neg2 b80) b7 b26 b27 (neg2 b5) (neg2 b2)
  have b214 : v 214 := u15x4 (d5873 v h) (neg2 b80) (neg2 b208) (neg2 b94) b444 b78 b476 b173 b63 b7 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d5892 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 86 ∨ v 336 ∨ v 288 ∨ v 444 ∨ v 292 ∨ v 340 ∨ v 339 ∨ v 291 ∨ v 443 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

end Cached8101.AsymSevenEight
