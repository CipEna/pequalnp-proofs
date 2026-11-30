import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup12

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8397 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 18 ∨ v 20 ∨ v 94 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b91 : ¬ v 91 := u17x0 (d8393 v h) (neg2 b18) b20 b328 b280 (neg2 b36) b223 b213 (neg2 b64) (neg2 b69) b25 b324 b276 b67 b135 (neg2 b22) (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b35 : ¬ v 35 := u19x0 (d8395 v h) (neg2 b39) b26 b108 (neg2 b18) b20 (neg2 b244) (neg2 b29) (neg2 b209) (neg2 b36) b223 b218 b213 (neg2 b69) b25 b67 b135 (neg2 b22) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u13x2 (d8391 v h) (neg2 b30) (neg2 b61) (neg2 b39) (neg2 b18) b20 b94 (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b2 : ¬ v 2 := u13x0 (d8396 v h) (neg2 b27) (neg2 b39) (neg2 b18) b179 b20 (neg2 b29) (neg2 b36) b223 b213 (neg2 b69) b25 (neg2 b611)
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8398 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 20 ∨ v 94 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b91 : ¬ v 91 := u17x0 (d8393 v h) (neg2 b18) b20 b328 b280 (neg2 b36) b223 b213 (neg2 b64) (neg2 b69) b25 b324 b276 b67 b135 (neg2 b22) (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b39 : ¬ v 39 := u10x0 (d8397 v h) (neg2 b18) b20 b94 (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b27 : ¬ v 27 := u4x0 h.g5.c436 (neg2 b30) (neg2 b35) (neg2 b38)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u11x11 (d5753 v h) b136 b444 b19 b289 b337 b443 b336 b288 b135 b6 b27

theorem d8399 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 30 ∨ v 443 ∨ v 192 ∨ ¬ v 3 ∨ v 444 ∨ ¬ v 102 ∨ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b27 : ¬ v 27 := u4x0 h.g5.c436 (neg2 b30) (neg2 b35) (neg2 b38)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u11x11 (d5753 v h) b136 b444 b19 b289 b337 b443 b336 b288 b135 b6 b27

theorem d8400 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 16 ∨ v 192 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 24 ∨ v 184 ∨ v 20 ∨ v 304 ∨ v 352 ∨ ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 84 ∨ v 475 ∨ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b39 : v 39 := u10x0 (d8399 v h) (neg2 b30) b443 b192 (neg2 b3) b444 (neg2 b102) b34 (neg2 b22) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b476 : v 476 := u9x5 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b443 b575 b19
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8401 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 94 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b18 : ¬ v 18 := u9x0 (d8398 v h) b20 b94 (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b12 : ¬ v 12 := u8x1 (d8376 v h) b87 b218 b8 b20 b223 (neg2 b22) (neg2 b611)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b30 : ¬ v 30 := u20x0 (d8400 v h) (neg2 b16) b192 (neg2 b3) (neg2 b2) (neg2 b93) b576 b444 (neg2 b24) b184 b20 b304 b352 (neg2 b102) (neg2 b29) (neg2 b84) b475 b34 (neg2 b22) (neg2 b611)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b6 : ¬ v 6 := u4x0 h.g2.c186 (neg2 b16) (neg2 b19) (neg2 b24)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  have b4 : v 4 := u13x11 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b26 : ¬ v 26 := u4x2 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b31)
  exact u6x6 h.g9.c822 b26 b150 b151 b152 b153 b154

theorem d8402 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 345 ∨ v 297 ∨ v 344 ∨ v 296 ∨ ¬ v 39 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 64 ∨ v 25 ∨ ¬ v 60 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d8403 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 39 ∨ v 95 ∨ ¬ v 92 ∨ v 358 ∨ v 310 ∨ ¬ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 218 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b555 : ¬ v 555 := u2x0 h.g32.c2826 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b556 : ¬ v 556 := u3x0 h.g32.c2844 (neg2 b60) b34
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b30 : v 30 := u12x0 (d8402 v h) b345 b297 b344 b296 (neg2 b39) (neg2 b101) (neg2 b36) (neg2 b64) b25 (neg2 b60) (neg2 b611)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b12 : ¬ v 12 := u4x0 h.g2.c195 (neg2 b16) (neg2 b22) (neg2 b24)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b27 : ¬ v 27 := u16x3 (d8379 v h) (neg2 b92) b12 (neg2 b29) b556 (neg2 b61) b95 (neg2 b84) (neg2 b173) b358 b310 b555 b539 b354 b306 (neg2 b611)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  exact u3x3 h.g27.c2429 (neg2 b476) (neg2 b61) b27

theorem d8405 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 69 ∨ ¬ v 64 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u5x5 (d4765 v h) b68 b69 b171 (neg2 b208) (neg2 b64)

theorem d8406 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u3x3 (d4228 v h) (neg2 b241) b170 b171

theorem d8407 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u3x3 (d4235 v h) (neg2 b242) b170 b171

theorem d8409 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr z))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d8411 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ v 547 ∨ v 17 ∨ v 19 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  exact u7x7 (d4086 v h) b17 (neg2 b323) b547 (neg2 b275) b447 b19 (neg2 b86)

theorem d8413 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b595 : v 595 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g37.c3264 (neg2 b595) (neg2 b371) b1

theorem d8414 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g30.c2670 (neg2 b539) (neg2 b371) b1

theorem d8415 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b567 : v 567 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g34.c2967 (neg2 b567) (neg2 b371) b1

theorem d8416 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 542 ∨ v 1 ∨ v 540 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u6x6 (d4606 v h) b1 b542 (neg2 b275) b540 (neg2 b84) (neg2 b371)

theorem d8417 (v : Nat → Prop) (h : Inputs v) : ¬ v 579 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b579 : v 579 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g35.c3090 (neg2 b579) (neg2 b371) b25

theorem d8418 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b607 : v 607 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g38.c3387 (neg2 b607) (neg2 b371) b25

theorem d8419 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b551 : v 551 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g32.c2793 (neg2 b551) (neg2 b371) b25

theorem d8420 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g27.c2418 (neg2 b475) (neg2 b371) b25

theorem d8421 (v : Nat → Prop) (h : Inputs v) : v 481 ∨ v 480 ∨ v 25 ∨ v 482 := by
  apply Classical.byContradiction
  intro rejected
  have b481 : ¬ v 481 := fun z => rejected (Or.inl z)
  have b480 : ¬ v 480 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  exact u5x5 h.g28.c2460 b25 b479 b480 b481 b482

theorem d8422 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g31.c2752 (neg2 b547) (neg2 b371) b17

theorem d8423 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g34.c3049 (neg2 b575) (neg2 b371) b17

theorem d8424 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b603 : v 603 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g38.c3346 (neg2 b603) (neg2 b371) b17

theorem d8425 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g26.c2292 (neg2 b443) (neg2 b371) b17

theorem d8426 (v : Nat → Prop) (h : Inputs v) : v 449 ∨ v 450 ∨ v 448 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b449 : ¬ v 449 := fun z => rejected (Or.inl z)
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inl z))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b447 : ¬ v 447 := u1x0 (d7626 v h) 
  exact u5x5 h.g26.c2334 b17 b447 b448 b449 b450

theorem d8429 (v : Nat → Prop) (h : Inputs v) : v 416 ∨ v 417 ∨ v 418 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b416 : ¬ v 416 := fun z => rejected (Or.inl z)
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inl z))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b415 : ¬ v 415 := u1x0 (d7625 v h) 
  exact u5x5 h.g25.c2208 b3 b415 b416 b417 b418

theorem d8434 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 243 ∨ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u5x5 (d4230 v h) (neg2 b243) b172 b35 b170 b171

theorem d8435 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ v 510 ∨ v 37 ∨ v 9 ∨ ¬ v 379 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u8x8 (d4101 v h) b33 (neg2 b379) (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9

theorem d8437 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g29.c2544 (neg2 b507) (neg2 b371) b33

theorem d8438 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g39.c3428 (neg2 b611) (neg2 b371) b33

theorem d8439 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : v 583 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g35.c3131 (neg2 b583) (neg2 b371) b33

theorem d8440 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b555 : v 555 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g32.c2834 (neg2 b555) (neg2 b371) b33

theorem d8441 (v : Nat → Prop) (h : Inputs v) : v 512 ∨ v 513 ∨ v 33 ∨ v 514 := by
  apply Classical.byContradiction
  intro rejected
  have b512 : ¬ v 512 := fun z => rejected (Or.inl z)
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  exact u5x5 h.g29.c2586 b33 b511 b512 b513 b514

theorem d8442 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b615 : v 615 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g39.c3469 (neg2 b615) (neg2 b371) b41

theorem d8447 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b619 : v 619 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g39.c3511 (neg2 b619) (neg2 b371) b49

theorem d8448 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g24.c2166 (neg2 b411) (neg2 b371) b3

theorem d8449 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b543 : v 543 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g31.c2711 (neg2 b543) (neg2 b371) b3

theorem d8450 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b571 : v 571 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g34.c3008 (neg2 b571) (neg2 b371) b3

theorem d8451 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b599 : v 599 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g37.c3305 (neg2 b599) (neg2 b371) b3

theorem d8452 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b591 : v 591 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g36.c3214 (neg2 b591) (neg2 b371) b49

theorem d8453 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b563 : v 563 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g33.c2917 (neg2 b563) (neg2 b371) b49

theorem d8459 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b559 : v 559 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g33.c2875 (neg2 b559) (neg2 b371) b41

theorem d8460 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b587 : v 587 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u3x3 h.g36.c3172 (neg2 b587) (neg2 b371) b41

theorem d8474 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 173 ∨ v 136 ∨ v 170 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u6x6 (d5002 v h) b173 b136 b135 b171 b170 b6

theorem d8475 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 27 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr z))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u4x4 (d4957 v h) (neg2 b207) b170 b171 b27

theorem d8494 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 36 ∨ v 27 ∨ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u5x5 (d6251 v h) b171 b172 b36 (neg2 b62) b27

theorem d8510 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u3x3 (d6527 v h) (neg2 b205) b171 b170

theorem d8511 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b171 : ¬ v 171 := u1x0 (d8148 v h) 
  exact u3x3 (d6511 v h) (neg2 b206) b171 b170

theorem d8539 (v : Nat → Prop) (h : Inputs v) : v 391 ∨ v 480 ∨ ¬ v 3 ∨ v 567 ∨ v 1 ∨ v 7 ∨ v 27 ∨ v 539 ∨ v 595 ∨ v 488 ∨ v 25 ∨ ¬ v 6 ∨ v 487 := by
  apply Classical.byContradiction
  intro rejected
  have b391 : ¬ v 391 := fun z => rejected (Or.inl z)
  have b480 : ¬ v 480 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  exact u14x14 (d6882 v h) b25 b487 b479 b595 b539 b567 b391 b480 b488 b1 (neg2 b6) b7 b27 (neg2 b3)

theorem d8562 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 346 ∨ v 298 ∨ v 476 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 69 ∨ v 475 ∨ ¬ v 60 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d8563 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 18 ∨ v 258 ∨ ¬ v 93 ∨ ¬ v 39 ∨ ¬ v 92 ∨ ¬ v 20 ∨ ¬ v 244 ∨ ¬ v 29 ∨ ¬ v 209 ∨ ¬ v 36 ∨ v 213 ∨ ¬ v 69 ∨ v 475 ∨ ¬ v 60 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b507 : ¬ v 507 := u5x0 (d7081 v h) b476 b475 (neg2 b209) (neg2 b244)
  have b85 : ¬ v 85 := u10x0 (d8562 v h) b346 b298 b476 (neg2 b92) (neg2 b36) (neg2 b69) b475 (neg2 b60) (neg2 b611)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b12 : ¬ v 12 := u8x0 (d8389 v h) b252 b253 (neg2 b30) (neg2 b24) (neg2 b29) (neg2 b22) (neg2 b611)
  have b540 : v 540 := u9x1 (d8388 v h) b12 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)
  have b2 : v 2 := u3x2 h.g31.c2680 (neg2 b540) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d8564 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b36 : v 36 := u7x2 (d6042 v h) b207 b208 b206 b241 b205 b170
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b20 : v 20 := u8x0 (d8401 v h) b94 (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b137 : ¬ v 137 := u17x0 (d8403 v h) (neg2 b39) b95 (neg2 b92) b358 b310 (neg2 b20) (neg2 b101) (neg2 b29) (neg2 b36) b218 (neg2 b64) (neg2 b69) b25 b34 (neg2 b22) (neg2 b611)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b30 : ¬ v 30 := u17x0 (d8563 v h) (neg2 b18) b258 (neg2 b93) (neg2 b39) (neg2 b92) (neg2 b20) (neg2 b244) (neg2 b29) (neg2 b209) (neg2 b36) b213 (neg2 b69) b475 (neg2 b60) (neg2 b22) (neg2 b611)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  exact u12x12 (d8402 v h) b30 b345 b297 b344 b296 (neg2 b39) (neg2 b101) (neg2 b36) (neg2 b64) b25 (neg2 b60) (neg2 b611)

theorem d8566 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 93 ∨ ¬ v 30 ∨ ¬ v 94 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  exact u4x4 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26) (neg2 b30)

theorem d8567 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 6 ∨ ¬ v 30 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ v 253 ∨ ¬ v 94 ∨ ¬ v 69 ∨ v 348 ∨ v 300 ∨ v 135 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b138 : ¬ v 138 := u5x0 (d8566 v h) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8568 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 92 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b183 : ¬ v 183 := u2x0 h.g10.c941 (neg2 b92)
  have b94 : v 94 := u7x0 (d8564 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b29 : v 29 := u8x7 (d5557 v h) b376 b242 b67 b206 b208 b240 b25
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b173 : ¬ v 173 := u14x0 (d8567 v h) (neg2 b6) (neg2 b30) b304 b352 (neg2 b29) b253 (neg2 b94) (neg2 b69) b348 b300 b135 (neg2 b22) (neg2 b611)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b412 : v 412 := u12x9 (d5811 v h) b34 (neg2 b102) b332 b284 (neg2 b94) b330 b282 b283 b331 b411 b26
  exact u3x3 h.g24.c2179 (neg2 b412) (neg2 b64) b12

theorem d8569 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : v 94 := u7x0 (d8564 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b208 : v 208 := u8x0 (d8568 v h) (neg2 b92) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b30 : ¬ v 30 := u5x2 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b94) (neg2 b22)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b109 : v 109 := u6x5 h.g7.c656 b3 b105 b106 b107 b108
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  exact u2x2 h.g7.c655 (neg2 b109) b16

theorem d8570 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 32 ∨ v 476 ∨ v 344 ∨ v 296 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 94 ∨ v 475 ∨ ¬ v 60 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b28 : ¬ v 28 := u4x0 h.g5.c442 (neg2 b32) (neg2 b36) (neg2 b40)
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d8571 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 344 ∨ v 296 ∨ v 8 ∨ v 158 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 64 ∨ v 25 ∨ v 34 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b101 : ¬ v 101 := u2x1 h.g8.c682 (neg2 b119)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b159 : ¬ v 159 := u11x0 (d8570 v h) (neg2 b32) b476 b344 b296 b8 (neg2 b36) (neg2 b94) b475 (neg2 b60) (neg2 b611)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d8572 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 209 ∨ ¬ v 36 ∨ v 67 ∨ v 170 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d8574 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 30 ∨ v 8 ∨ v 262 ∨ v 257 ∨ ¬ v 3 ∨ v 263 ∨ v 217 ∨ v 240 ∨ v 67 ∨ v 170 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b102 : ¬ v 102 := u2x1 h.g9.c834 (neg2 b159)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b29 : v 29 := u6x0 h.g14.c1250 b260 b261 b262 b263 b264
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b17 : ¬ v 17 := u4x2 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b23)
  exact u4x4 (d8371 v h) (neg2 b172) b67 b17 b68

theorem d8575 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : v 94 := u7x0 (d8564 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b452 : ¬ v 452 := u2x0 h.g26.c2338 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b92 : ¬ v 92 := u8x0 (d8569 v h) (neg2 b36) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b30 : v 30 := u12x0 (d8571 v h) b344 b296 b8 b158 (neg2 b36) (neg2 b94) (neg2 b64) b25 b34 (neg2 b22) (neg2 b611)
  have b159 : ¬ v 159 := u13x0 (d8574 v h) (neg2 b30) b8 b262 b257 (neg2 b3) b263 b217 b240 b67 b170 (neg2 b22) (neg2 b611)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b209 : v 209 := u7x1 (d8572 v h) (neg2 b38) (neg2 b36) b67 b170 (neg2 b22) (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b476 : v 476 := u11x10 (d6317 v h) b28 (neg2 b94) (neg2 b101) b296 b344 b343 b295 b475 b342 b294
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u4x2 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b18 : ¬ v 18 := u4x0 h.g3.c319 (neg2 b22) (neg2 b26) (neg2 b30)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b459 : ¬ v 459 := u2x0 h.g27.c2357 b377
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  exact u9x9 (d6492 v h) b335 (neg2 b29) b21 b459 b451 b460 b452 (neg2 b26) b18

theorem d8576 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ ¬ v 173 ∨ v 218 ∨ v 443 ∨ ¬ v 85 ∨ v 346 ∨ v 298 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 217 ∨ v 25 ∨ ¬ v 60 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b18 : ¬ v 18 := u4x0 h.g3.c319 (neg2 b22) (neg2 b26) (neg2 b30)
  exact u3x3 h.g26.c2302 (neg2 b444) (neg2 b60) b18

theorem d8577 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 344 ∨ v 296 ∨ ¬ v 20 ∨ ¬ v 173 ∨ v 443 ∨ v 346 ∨ v 298 ∨ ¬ v 208 ∨ ¬ v 94 ∨ v 475 ∨ ¬ v 60 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b18 : ¬ v 18 := u4x0 h.g3.c319 (neg2 b22) (neg2 b26) (neg2 b30)
  exact u3x3 h.g26.c2302 (neg2 b444) (neg2 b60) b18

theorem d8579 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 20 ∨ ¬ v 38 ∨ v 286 ∨ ¬ v 208 ∨ ¬ v 69 ∨ v 282 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b433 : v 433 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b41 : ¬ v 41 := u4x2 h.g6.c509 (neg2 b33) (neg2 b38) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b46)
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  exact u6x6 h.g15.c1333 (neg2 b281) b282 b283 b284 b285 b286

theorem d8580 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 209 ∨ v 286 ∨ v 334 ∨ ¬ v 208 ∨ v 432 ∨ ¬ v 69 ∨ v 67 ∨ v 170 ∨ v 431 ∨ v 330 ∨ v 282 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b431 : ¬ v 431 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g4.c341 (neg2 b22) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b433 : ¬ v 433 := u9x0 (d8579 v h) (neg2 b20) (neg2 b38) b286 (neg2 b208) (neg2 b69) b282 (neg2 b22) (neg2 b611)
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b54 : v 54 := u2x1 h.g25.c2251 (neg2 b434)
  have b49 : ¬ v 49 := u4x2 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b54)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  exact u6x6 h.g19.c1705 (neg2 b329) b330 b331 b332 b333 b334

theorem d8581 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 12 ∨ ¬ v 20 ∨ v 286 ∨ v 334 ∨ ¬ v 208 ∨ v 432 ∨ ¬ v 69 ∨ v 431 ∨ v 330 ∨ v 282 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b431 : ¬ v 431 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b433 : ¬ v 433 := u9x0 (d8579 v h) (neg2 b20) (neg2 b38) b286 (neg2 b208) (neg2 b69) b282 (neg2 b22) (neg2 b611)
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b54 : v 54 := u2x1 h.g25.c2251 (neg2 b434)
  have b49 : ¬ v 49 := u4x2 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b54)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  exact u6x6 h.g19.c1705 (neg2 b329) b330 b331 b332 b333 b334

theorem d8582 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 92 ∨ v 209 ∨ v 286 ∨ v 334 ∨ ¬ v 102 ∨ ¬ v 62 ∨ ¬ v 208 ∨ v 432 ∨ ¬ v 69 ∨ v 431 ∨ ¬ v 60 ∨ v 135 ∨ v 330 ∨ v 282 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b431 : ¬ v 431 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b309 : ¬ v 309 := u3x0 h.g17.c1547 (neg2 b92) b12
  have b357 : ¬ v 357 := u3x0 h.g21.c1919 (neg2 b92) b12
  have b38 : ¬ v 38 := u13x0 (d8581 v h) b12 (neg2 b20) b286 b334 (neg2 b208) b432 (neg2 b69) b431 b330 b282 (neg2 b22) (neg2 b611)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b540 : v 540 := u9x1 (d8388 v h) b12 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b2 : v 2 := u3x2 h.g31.c2680 (neg2 b540) (neg2 b60)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : ¬ v 85 := u5x0 h.g31.c2702 b543 b544 b545 b546
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d8583 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 411 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b36 : ¬ v 36 := u7x0 (d8575 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b157 : ¬ v 157 := u14x0 (d8580 v h) b209 b286 b334 (neg2 b208) b432 (neg2 b69) b67 b170 b431 b330 b282 (neg2 b22) (neg2 b611)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b173 : ¬ v 173 := u17x0 (d8582 v h) (neg2 b92) b209 b286 b334 (neg2 b102) (neg2 b62) (neg2 b208) b432 (neg2 b69) b431 (neg2 b60) b135 b330 b282 (neg2 b22) (neg2 b611)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u9x9 (d8388 v h) b12 b540 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)

theorem d8588 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 346 ∨ v 298 ∨ ¬ v 27 ∨ ¬ v 94 ∨ ¬ v 84 ∨ v 475 ∨ ¬ v 60 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d8591 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 340 ∨ ¬ v 208 ∨ ¬ v 8 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 443 ∨ v 88 ∨ ¬ v 22 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b452 : ¬ v 452 := u2x0 h.g26.c2338 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u12x0 (d8588 v h) (neg2 b2) (neg2 b6) (neg2 b8) b346 b298 (neg2 b27) (neg2 b94) (neg2 b84) b475 (neg2 b60) (neg2 b611)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b451 : ¬ v 451 := u2x0 h.g26.c2335 b377
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b30 : ¬ v 30 := u14x0 (d8577 v h) b344 b296 (neg2 b20) (neg2 b173) b443 b346 b298 (neg2 b208) (neg2 b94) b475 (neg2 b60) (neg2 b22) (neg2 b611)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b9 : v 9 := u14x12 (d6271 v h) b95 b263 b255 b245 b88 b260 (neg2 b26) b261 b256 b246 b257 (neg2 b18) (neg2 b2)
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d8595 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 340 ∨ v 8 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : v 19 := u3x2 h.g20.c1791 (neg2 b340) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  exact u4x4 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d8596 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 340 ∨ ¬ v 22 ∨ v 159 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b100 : ¬ v 100 := u3x1 h.g20.c1791 (neg2 b340) b19
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b372 : v 372 := u4x3 (d6998 v h) (neg2 b411) (neg2 b69) (neg2 b137)
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d8597 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 8 ∨ ¬ v 22 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b36 : v 36 := u7x0 (d8595 v h) (neg2 b340) b8 (neg2 b102) (neg2 b85) (neg2 b69) (neg2 b611)
  have b20 : ¬ v 20 := u9x0 (d8596 v h) (neg2 b36) b6 (neg2 b35) (neg2 b340) (neg2 b22) b159 (neg2 b69) (neg2 b611)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b52 : v 52 := u3x2 h.g12.c1056 (neg2 b209) (neg2 b104)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b27 : v 27 := u3x2 h.g20.c1792 (neg2 b340) (neg2 b101)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b348 : ¬ v 348 := u3x0 h.g21.c1854 (neg2 b75) b37
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b350 : ¬ v 350 := u2x0 h.g21.c1864 b90
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b360 : ¬ v 360 := u2x0 h.g22.c1937 (neg2 b63)
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b480 : v 480 := u4x1 (d8421 v h) b481 b25 b482
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d8598 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ v 350 ∨ ¬ v 31 ∨ ¬ v 27 ∨ v 348 ∨ v 352 ∨ ¬ v 173 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b534 : v 534 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  have b55 : v 55 := u2x1 h.g30.c2640 (neg2 b534)
  have b351 : v 351 := u6x4 h.g21.c1840 (neg2 b347) b348 b349 b350 b352
  have b51 : ¬ v 51 := u4x2 h.g5.c493 (neg2 b27) (neg2 b31) (neg2 b55)
  have b97 : v 97 := u2x1 h.g21.c1871 (neg2 b351)
  exact u3x3 h.g10.c911 (neg2 b173) (neg2 b97) b51

theorem d8599 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 475 ∨ v 20 ∨ v 39 ∨ ¬ v 14 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 173 ∨ v 8 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b532 : ¬ v 532 := u2x0 h.g30.c2634 (neg2 b65)
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b531 : ¬ v 531 := u2x0 h.g30.c2631 b379
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b10 : ¬ v 10 := u4x0 h.g2.c220 (neg2 b14) (neg2 b29) (neg2 b31)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b534 : ¬ v 534 := u8x0 (d8598 v h) b350 (neg2 b31) (neg2 b27) b348 b352 (neg2 b173) b349
  have b533 : v 533 := u5x3 h.g30.c2641 b39 b531 b532 b534
  have b299 : v 299 := u2x1 h.g30.c2635 (neg2 b533)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b303 : v 303 := u6x4 h.g17.c1468 (neg2 b299) b300 b301 b302 b304
  have b43 : ¬ v 43 := u4x2 h.g5.c465 (neg2 b27) (neg2 b31) (neg2 b47)
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  exact u3x3 h.g10.c910 (neg2 b173) (neg2 b96) b43

theorem d8600 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 20 ∨ ¬ v 22 ∨ v 179 ∨ ¬ v 14 ∨ ¬ v 209 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 6 ∨ v 8 ∨ v 159 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b27 : ¬ v 27 := u15x0 (d8599 v h) b475 b20 b39 (neg2 b14) b304 b352 (neg2 b29) (neg2 b101) (neg2 b35) (neg2 b36) (neg2 b173) b8 (neg2 b85) (neg2 b611)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b24)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b19 : v 19 := u11x2 (d5753 v h) b136 b444 b289 b337 b443 b336 b288 b135 b6 b27
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b372 : v 372 := u4x3 (d6998 v h) (neg2 b411) (neg2 b69) (neg2 b137)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d8601 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 22 ∨ ¬ v 14 ∨ v 189 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  exact u4x4 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d8602 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 179 ∨ ¬ v 14 ∨ ¬ v 209 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 6 ∨ v 8 ∨ v 159 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b25 : ¬ v 25 := u8x0 (d8601 v h) (neg2 b22) (neg2 b14) b189 (neg2 b35) (neg2 b3) (neg2 b69) (neg2 b611)
  have b20 : v 20 := u14x1 (d8600 v h) b25 (neg2 b22) b179 (neg2 b14) (neg2 b209) (neg2 b35) (neg2 b36) b6 b8 b159 (neg2 b85) (neg2 b69) (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b372 : v 372 := u4x3 (d6998 v h) (neg2 b411) (neg2 b69) (neg2 b137)
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d8603 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 149 ∨ ¬ v 209 ∨ ¬ v 93 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  exact u3x3 h.g12.c1051 (neg2 b209) (neg2 b98) b7

theorem d8604 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 575 ∨ v 316 ∨ v 364 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 8 ∨ ¬ v 209 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b22 : v 22 := u8x0 (d8603 v h) b17 (neg2 b20) (neg2 b2) b149 (neg2 b209) (neg2 b93) (neg2 b611)
  have b340 : ¬ v 340 := u7x0 (d8597 v h) b8 (neg2 b22) (neg2 b102) (neg2 b85) (neg2 b69) (neg2 b611)
  have b179 : v 179 := u12x1 (d8602 v h) (neg2 b22) (neg2 b14) (neg2 b209) (neg2 b35) (neg2 b36) b6 b8 b159 (neg2 b85) (neg2 b69) (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d8605 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 38 ∨ ¬ v 60 ∨ v 309 ∨ v 357 ∨ v 179 ∨ v 345 ∨ v 297 ∨ v 177 ∨ ¬ v 2 ∨ ¬ v 65 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 8 ∨ ¬ v 244 ∨ ¬ v 29 ∨ ¬ v 209 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b354 : ¬ v 354 := u2x0 h.g21.c1893 (neg2 b65)
  have b306 : ¬ v 306 := u2x0 h.g17.c1521 (neg2 b65)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b310 : ¬ v 310 := u3x0 h.g17.c1553 (neg2 b98) b11
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b378 : v 378 := u9x7 (d4336 v h) b28 b476 b345 b297 (neg2 b101) b344 b296 (neg2 b65)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d8606 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 209 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b67 : ¬ v 67 := u2x0 h.g7.c606 (neg2 b65)
  have b135 : ¬ v 135 := u2x0 h.g8.c744 (neg2 b65)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b20 : ¬ v 20 := u13x0 (d8604 v h) (neg2 b2) (neg2 b69) b575 b316 b364 (neg2 b14) (neg2 b35) b8 (neg2 b209) b6 (neg2 b85) (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b22 : ¬ v 22 := u12x0 (d8602 v h) b179 (neg2 b14) (neg2 b209) (neg2 b35) (neg2 b36) b6 b8 b159 (neg2 b85) (neg2 b69) (neg2 b611)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b357 : ¬ v 357 := u3x0 h.g21.c1920 (neg2 b93) b22
  have b309 : ¬ v 309 := u3x0 h.g17.c1548 (neg2 b93) b22
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b34 : ¬ v 34 := u15x13 (d8375 v h) (neg2 b2) (neg2 b209) (neg2 b35) (neg2 b173) (neg2 b102) b360 b342 b336 b312 b294 b288 b135 (neg2 b18) (neg2 b611)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b98 : ¬ v 98 := u19x0 (d8605 v h) (neg2 b38) (neg2 b60) b309 b357 b179 b345 b297 b177 (neg2 b2) (neg2 b65) (neg2 b14) (neg2 b35) b8 (neg2 b244) (neg2 b29) (neg2 b209) (neg2 b85) (neg2 b611)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b475 : v 475 := u15x1 (d8599 v h) (neg2 b27) b20 b39 (neg2 b14) b304 b352 (neg2 b29) (neg2 b101) (neg2 b35) (neg2 b36) (neg2 b173) b8 (neg2 b85) (neg2 b611)
  exact u2x2 (d8420 v h) b25 (neg2 b475)

theorem d8607 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 209 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b14 : ¬ v 14 := u8x0 (d8606 v h) (neg2 b35) (neg2 b3) b8 (neg2 b209) b6 (neg2 b85) (neg2 b611)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b135 : ¬ v 135 := u4x0 (d4999 v h) b67 b71 b70
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  exact u2x2 h.g7.c678 (neg2 b118) b91

theorem d8608 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 314 ∨ v 362 ∨ v 23 ∨ v 14 ∨ ¬ v 39 ∨ ¬ v 61 ∨ v 8 ∨ ¬ v 2 ∨ v 187 ∨ ¬ v 69 ∨ ¬ v 93 ∨ ¬ v 64 ∨ ¬ v 22 ∨ v 575 ∨ ¬ v 209 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inl z))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g42.c3934 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b411 : v 411 := u6x4 (d8583 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) (neg2 b611)
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b34 : v 34 := u3x2 h.g39.c3429 (neg2 b611) (neg2 b376)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b567 : ¬ v 567 := u2x0 h.g33.c2959 b381
  have b568 : v 568 := u5x2 h.g33.c2958 (neg2 b91) b567 b569 b570
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  exact u3x3 h.g34.c2979 (neg2 b568) (neg2 b62) b7

theorem d8609 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 6 ∨ v 179 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 22 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b372 : v 372 := u4x3 (d6998 v h) (neg2 b411) (neg2 b69) (neg2 b137)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d8610 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 20 ∨ ¬ v 209 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g42.c3934 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b100 : ¬ v 100 := u17x0 (d8608 v h) b314 b362 b23 b14 (neg2 b39) (neg2 b61) b8 (neg2 b2) b187 (neg2 b69) (neg2 b93) (neg2 b64) (neg2 b22) b575 (neg2 b209) (neg2 b611)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b34 : ¬ v 34 := u10x0 (d8609 v h) (neg2 b6) b179 (neg2 b16) (neg2 b39) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b22) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b25 : v 25 := u6x2 (d8583 v h) (neg2 b64) (neg2 b69) (neg2 b22) b411 (neg2 b611)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d8611 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 20 ∨ ¬ v 209 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g42.c3934 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : v 35 := u7x0 (d8610 v h) (neg2 b137) (neg2 b2) (neg2 b22) (neg2 b20) (neg2 b209) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u7x7 (d8607 v h) (neg2 b35) (neg2 b3) b8 (neg2 b209) b6 (neg2 b85) (neg2 b611)

theorem d8612 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 20 ∨ ¬ v 209 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g42.c3934 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b348 : ¬ v 348 := u2x0 h.g21.c1847 (neg2 b64)
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : ¬ v 137 := u6x0 (d8611 v h) (neg2 b2) (neg2 b22) (neg2 b20) (neg2 b209) (neg2 b611)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b25 : v 25 := u6x2 (d8583 v h) (neg2 b64) (neg2 b69) (neg2 b22) b411 (neg2 b611)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b9 : v 9 := u14x12 (d6271 v h) b95 b263 b255 b245 b88 b260 (neg2 b26) b261 b256 b246 b257 (neg2 b18) (neg2 b2)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d8613 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 20 ∨ ¬ v 209 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g42.c3934 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b282 : ¬ v 282 := u2x0 h.g15.c1340 (neg2 b64)
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b2 : ¬ v 2 := u5x0 (d8612 v h) (neg2 b22) (neg2 b20) (neg2 b209) (neg2 b611)
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b25 : v 25 := u6x2 (d8583 v h) (neg2 b64) (neg2 b69) (neg2 b22) b411 (neg2 b611)
  have b12 : v 12 := u9x0 (d8388 v h) b540 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8615 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 34 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 2 ∨ v 112 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d8616 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 36 ∨ v 218 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d8617 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 39 ∨ v 179 ∨ ¬ v 36 ∨ ¬ v 209 ∨ ¬ v 84 ∨ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b135 : ¬ v 135 := u3x0 h.g8.c746 (neg2 b57) b2
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b144 : v 144 := u6x5 h.g9.c794 b2 b140 b141 b142 b143
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g12.c1052 (neg2 b209) (neg2 b99) b8

theorem d8618 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 152 ∨ ¬ v 17 ∨ ¬ v 39 ∨ v 154 ∨ ¬ v 18 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  exact u6x6 h.g9.c822 b26 b150 b151 b152 b153 b154

theorem d8619 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 540 ∨ v 373 ∨ ¬ v 61 ∨ ¬ v 5 ∨ v 248 ∨ v 1 ∨ v 7 ∨ v 8 ∨ ¬ v 29 ∨ v 218 ∨ ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b476 : v 476 := u8x6 (d7682 v h) b540 b1 b373 b25 b372 b7 (neg2 b84)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  exact u3x3 h.g27.c2429 (neg2 b476) (neg2 b61) b27

theorem d8620 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 61 ∨ v 95 ∨ ¬ v 39 ∨ v 154 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b152 : v 152 := u7x1 (d8618 v h) (neg2 b25) (neg2 b17) (neg2 b39) b154 (neg2 b18) (neg2 b611)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : v 10 := u10x8 (d6434 v h) b88 b251 b95 b21 b255 b250 (neg2 b17) b256 (neg2 b3)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d8621 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 61 ∨ ¬ v 5 ∨ v 95 ∨ ¬ v 39 ∨ v 189 ∨ v 154 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b17 : ¬ v 17 := u13x0 (d8620 v h) (neg2 b25) (neg2 b61) b95 (neg2 b39) b154 b304 b352 (neg2 b29) (neg2 b18) (neg2 b93) (neg2 b69) (neg2 b611)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b88 : v 88 := u9x0 (d6239 v h) b95 b81 b250 b245 (neg2 b6) b10 b9 (neg2 b5)
  exact u12x12 (d6878 v h) (neg2 b88) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37

theorem d8622 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 95 ∨ ¬ v 39 ∨ v 7 ∨ ¬ v 13 ∨ v 8 ∨ v 189 ∨ v 154 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 173 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b35 : ¬ v 35 := u4x2 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b39)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b25 : ¬ v 25 := u16x0 (d8621 v h) (neg2 b61) (neg2 b5) b95 (neg2 b39) b189 b154 b304 b352 (neg2 b29) (neg2 b18) (neg2 b93) (neg2 b92) (neg2 b6) (neg2 b69) (neg2 b611)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d8624 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 213 ∨ ¬ v 93 ∨ v 149 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b20 : v 20 := u12x8 (d6300 v h) (neg2 b69) b221 b211 b25 b220 b210 b213 b223 (neg2 b18) b7 (neg2 b2)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 (d8613 v h) (neg2 b20) (neg2 b209) (neg2 b611)
  exact u8x8 (d8603 v h) b22 b17 (neg2 b20) (neg2 b2) b149 (neg2 b209) (neg2 b93) (neg2 b611)

theorem d8625 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 411 ∨ v 27 ∨ ¬ v 30 ∨ v 113 ∨ v 114 ∨ v 189 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 39 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b64 : ¬ v 64 := u6x0 (d8583 v h) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  exact u3x3 h.g39.c3433 (neg2 b611) (neg2 b380) b38

theorem d8626 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 92 ∨ ¬ v 61 ∨ ¬ v 16 ∨ v 5 ∨ v 8 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 25 ∨ ¬ v 18 ∨ ¬ v 39 ∨ v 7 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b173 : v 173 := u4x1 (d8177 v h) b58 b67 b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b2 : ¬ v 2 := u10x0 (d8624 v h) b213 (neg2 b93) b149 (neg2 b209) (neg2 b69) b25 (neg2 b18) b7 (neg2 b611)
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b372 : v 372 := u8x4 (d7682 v h) b540 b1 b373 b25 b7 b476 (neg2 b84)
  have b378 : ¬ v 378 := u3x1 h.g23.c2042 (neg2 b372) b7
  have b376 : ¬ v 376 := u3x1 h.g23.c2040 (neg2 b372) b2
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b412 : ¬ v 412 := u3x0 h.g24.c2177 (neg2 b62) b8
  have b17 : v 17 := u11x0 (d8625 v h) b411 b27 (neg2 b30) b113 b114 b189 (neg2 b69) b25 (neg2 b39) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8627 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 109 ∨ ¬ v 173 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 27 ∨ ¬ v 17 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b3 : v 3 := u6x0 h.g7.c656 b105 b106 b107 b108 b109
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d8628 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 17 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b218 : v 218 := u7x4 (d8616 v h) (neg2 b85) (neg2 b17) (neg2 b24) (neg2 b36) (neg2 b69) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d8629 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 209 ∨ ¬ v 27 ∨ v 223 ∨ ¬ v 39 ∨ v 25 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u8x6 (d8617 v h) (neg2 b7) (neg2 b39) b179 (neg2 b36) (neg2 b209) (neg2 b84) (neg2 b611)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b213 : v 213 := u13x9 (d8396 v h) (neg2 b2) (neg2 b27) (neg2 b39) (neg2 b18) b179 b20 (neg2 b29) (neg2 b36) b223 (neg2 b69) b25 (neg2 b611)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d8630 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 30 ∨ ¬ v 27 ∨ ¬ v 39 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b85 : ¬ v 85 := u7x0 (d8628 v h) (neg2 b24) (neg2 b36) (neg2 b39) (neg2 b17) (neg2 b69) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b109 : v 109 := u9x1 (d8627 v h) (neg2 b92) (neg2 b173) (neg2 b24) (neg2 b29) (neg2 b30) (neg2 b27) (neg2 b17) (neg2 b611)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  exact u10x10 (d8629 v h) (neg2 b7) (neg2 b18) b20 (neg2 b209) (neg2 b27) b223 (neg2 b39) b25 (neg2 b69) (neg2 b611)

theorem d8631 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 39 ∨ v 209 ∨ ¬ v 17 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u7x7 (d8628 v h) (neg2 b85) (neg2 b24) (neg2 b36) (neg2 b39) (neg2 b17) (neg2 b69) (neg2 b611)

theorem d8632 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 39 ∨ v 209 ∨ ¬ v 17 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u6x0 (d8631 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  exact u5x5 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)

theorem d8633 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 259 ∨ v 248 ∨ ¬ v 16 ∨ ¬ v 2 ∨ v 67 ∨ v 258 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d8635 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 173 ∨ ¬ v 137 ∨ v 24 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b412 : ¬ v 412 := u3x0 h.g24.c2177 (neg2 b62) b8
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b26 : ¬ v 26 := u14x6 (d6271 v h) b95 b263 b255 b245 b88 b260 b261 b256 b246 b257 (neg2 b18) b9 (neg2 b2)
  exact u12x12 (d5811 v h) b34 (neg2 b102) b332 b284 (neg2 b94) b330 b282 b283 b331 b412 b411 b26

theorem d8636 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 257 ∨ ¬ v 21 ∨ v 95 ∨ v 9 ∨ ¬ v 18 ∨ ¬ v 173 ∨ ¬ v 137 ∨ v 224 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b26 : ¬ v 26 := u13x6 (d6767 v h) b95 b260 b255 b245 b257 b88 b261 b256 b246 (neg2 b18) b9 (neg2 b2)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : ¬ v 94 := u12x4 (d5811 v h) b34 (neg2 b102) b332 b284 b330 b282 b283 b331 b412 b411 b26
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d8637 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 344 ∨ v 296 ∨ ¬ v 27 ∨ v 475 ∨ v 346 ∨ v 298 ∨ ¬ v 208 ∨ v 342 ∨ v 294 ∨ ¬ v 22 ∨ v 257 ∨ v 119 ∨ v 194 ∨ v 95 ∨ v 9 ∨ ¬ v 18 ∨ v 192 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 443 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b30 : ¬ v 30 := u14x0 (d8577 v h) b344 b296 (neg2 b20) (neg2 b173) b443 b346 b298 (neg2 b208) (neg2 b94) b475 (neg2 b60) (neg2 b22) (neg2 b611)
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b26 : ¬ v 26 := u13x6 (d6767 v h) b95 b260 b255 b245 b257 b88 b261 b256 b246 (neg2 b18) b9 (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b154 : v 154 := u6x5 h.g9.c822 b26 b150 b151 b152 b153
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b28 : v 28 := u12x0 (d5231 v h) b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b25) (neg2 b28)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d8638 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 22 ∨ v 257 ∨ ¬ v 21 ∨ v 95 ∨ v 9 ∨ ¬ v 18 ∨ v 192 ∨ ¬ v 173 ∨ ¬ v 137 ∨ v 443 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b376 : v 376 := u24x0 (d8637 v h) b344 b296 (neg2 b27) b475 b346 b298 (neg2 b208) b342 b294 (neg2 b22) b257 b119 b194 b95 b9 (neg2 b18) b192 (neg2 b173) (neg2 b3) (neg2 b2) (neg2 b137) b443 (neg2 b611)
  have b34 : v 34 := u3x2 h.g39.c3429 (neg2 b611) (neg2 b376)
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b35 : ¬ v 35 := u6x1 (d8372 v h) b209 (neg2 b18) (neg2 b34) (neg2 b22) (neg2 b611)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : v 28 := u12x0 (d5231 v h) b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475
  exact u4x4 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b28) (neg2 b29)

theorem d8639 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 22 ∨ v 159 ∨ ¬ v 18 ∨ ¬ v 137 ∨ v 205 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b209 : ¬ v 209 := u4x2 (d8613 v h) (neg2 b22) (neg2 b20) (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b92 : ¬ v 92 := u5x1 (d4349 v h) b8 b209 (neg2 b137) b205
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  exact u6x6 h.g9.c836 b34 b155 b156 b157 b158 b159

theorem d8641 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 17 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x0 (d8613 v h) (neg2 b20) (neg2 b209) (neg2 b611)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : v 149 := u8x4 (d8603 v h) b22 b17 (neg2 b20) (neg2 b2) (neg2 b209) (neg2 b93) (neg2 b611)
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d8642 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 114 ∨ ¬ v 94 ∨ ¬ v 60 ∨ ¬ v 20 ∨ v 344 ∨ v 296 ∨ v 342 ∨ v 294 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b244 : ¬ v 244 := u3x0 h.g13.c1189 (neg2 b98) b9
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 h.g27.c2424 (neg2 b382) b32
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  exact u3x3 h.g27.c2428 (neg2 b476) (neg2 b60) b26

theorem d8643 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 154 ∨ ¬ v 38 ∨ v 298 ∨ v 346 ∨ v 153 ∨ ¬ v 94 ∨ ¬ v 60 ∨ v 344 ∨ v 296 ∨ v 342 ∨ v 294 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b25 : ¬ v 25 := u4x0 h.g5.c425 (neg2 b30) (neg2 b33) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d8644 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 9 ∨ ¬ v 24 ∨ v 263 ∨ v 262 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  exact u2x2 h.g14.c1249 (neg2 b264) b32

theorem d8645 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b209 : ¬ v 209 := u7x0 (d8641 v h) b17 (neg2 b20) b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b92 : ¬ v 92 := u5x1 (d4349 v h) b8 b209 (neg2 b137) b205
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b21 : ¬ v 21 := u13x0 (d8642 v h) (neg2 b114) (neg2 b94) (neg2 b60) (neg2 b20) b344 b296 b342 b294 (neg2 b18) (neg2 b2) (neg2 b69) (neg2 b611)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b26 : ¬ v 26 := u8x0 (d8644 v h) (neg2 b9) (neg2 b24) b263 b262 (neg2 b18) (neg2 b2) (neg2 b611)
  have b154 : v 154 := u14x1 (d8643 v h) b26 (neg2 b38) b298 b346 b153 (neg2 b94) (neg2 b60) b344 b296 b342 b294 (neg2 b36) (neg2 b611)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d8646 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 173 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b209 : ¬ v 209 := u7x0 (d8641 v h) b17 (neg2 b20) b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b114 : ¬ v 114 := u9x0 (d8645 v h) (neg2 b94) (neg2 b20) (neg2 b36) (neg2 b18) (neg2 b93) (neg2 b137) (neg2 b69) (neg2 b611)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b159 : v 159 := u9x4 (d8639 v h) (neg2 b20) b8 (neg2 b36) (neg2 b22) (neg2 b18) (neg2 b137) b205 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b102 : ¬ v 102 := u2x1 h.g9.c834 (neg2 b159)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b25 : v 25 := u6x2 (d8583 v h) (neg2 b64) (neg2 b69) (neg2 b22) b411 (neg2 b611)
  have b35 : v 35 := u4x0 (d8434 v h) (neg2 b243) b172 b170
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d8647 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 173 ∨ v 159 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b25 : v 25 := u6x2 (d8583 v h) (neg2 b64) (neg2 b69) (neg2 b22) b411 (neg2 b611)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d8648 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 20 ∨ ¬ v 209 ∨ v 114 ∨ ¬ v 102 ∨ ¬ v 18 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b34 : v 34 := u8x0 (d8647 v h) (neg2 b22) (neg2 b27) (neg2 b173) b159 (neg2 b137) b38 (neg2 b611)
  have b35 : ¬ v 35 := u15x2 (d8375 v h) (neg2 b2) (neg2 b209) (neg2 b173) (neg2 b102) b360 b342 b336 b312 b294 b288 b135 (neg2 b18) (neg2 b34) (neg2 b611)
  have b87 : ¬ v 87 := u7x0 (d8383 v h) (neg2 b94) (neg2 b69) b139 b135 (neg2 b34) (neg2 b611)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : ¬ v 39 := u9x4 (d8380 v h) (neg2 b2) b87 (neg2 b36) b20 b223 (neg2 b18) (neg2 b34) (neg2 b611)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d8649 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 209 ∨ v 114 ∨ ¬ v 102 ∨ ¬ v 18 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : v 17 := u12x0 (d8648 v h) b20 (neg2 b209) b114 (neg2 b102) (neg2 b18) (neg2 b137) b38 (neg2 b36) (neg2 b94) (neg2 b2) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b24 : ¬ v 24 := u7x1 (d8628 v h) (neg2 b85) (neg2 b36) (neg2 b39) (neg2 b17) (neg2 b69) (neg2 b611)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u6x6 h.g12.c1098 b20 b220 b221 b222 b223 b224

theorem d8650 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 137 ∨ ¬ v 64 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b173 : ¬ v 173 := u7x3 (d8646 v h) (neg2 b20) (neg2 b36) (neg2 b18) (neg2 b137) (neg2 b69) (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d8651 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 159 ∨ v 20 ∨ ¬ v 18 ∨ v 8 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b92 : ¬ v 92 := u5x1 (d4349 v h) b8 b209 (neg2 b137) b205
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d8652 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 18 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b20 : ¬ v 20 := u6x0 (d8650 v h) (neg2 b18) (neg2 b137) (neg2 b64) (neg2 b36) (neg2 b611)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b209 : v 209 := u8x0 (d8651 v h) b159 b20 (neg2 b18) b8 (neg2 b137) b38 (neg2 b611)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b114 : v 114 := u11x2 (d8649 v h) b20 (neg2 b209) (neg2 b102) (neg2 b18) (neg2 b137) b38 (neg2 b36) (neg2 b94) (neg2 b2) (neg2 b611)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b475 : v 475 := u10x7 (d8562 v h) (neg2 b85) b346 b298 b476 (neg2 b92) (neg2 b36) (neg2 b69) (neg2 b60) (neg2 b611)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b32 : v 32 := u3x2 h.g27.c2424 (neg2 b475) (neg2 b382)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d8653 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b20 : ¬ v 20 := u6x0 (d8650 v h) (neg2 b18) (neg2 b137) (neg2 b64) (neg2 b36) (neg2 b611)
  have b102 : ¬ v 102 := u8x0 (d8652 v h) (neg2 b18) (neg2 b137) b38 (neg2 b36) (neg2 b94) (neg2 b2) (neg2 b611)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b159 : v 159 := u8x1 (d8651 v h) b209 b20 (neg2 b18) b8 (neg2 b137) b38 (neg2 b611)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b24 : ¬ v 24 := u4x1 h.g4.c343 (neg2 b17) (neg2 b33) (neg2 b40)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d8654 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 443 ∨ v 291 ∨ v 339 ∨ v 25 ∨ v 6 ∨ v 138 ∨ ¬ v 137 ∨ ¬ v 64 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b444 : v 444 := u12x10 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b6
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u6x6 (d8583 v h) (neg2 b64) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)

theorem d8655 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 443 ∨ v 475 ∨ v 291 ∨ v 339 ∨ ¬ v 21 ∨ v 28 ∨ v 6 ∨ v 138 ∨ v 344 ∨ v 296 ∨ v 8 ∨ ¬ v 29 ∨ ¬ v 94 ∨ ¬ v 64 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b444 : v 444 := u12x10 (d5058 v h) b78 b292 b340 b138 b291 b339 b289 b337 b443 b135 b6
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d8656 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 243 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b18 : ¬ v 18 := u7x0 (d8653 v h) (neg2 b137) b38 (neg2 b36) (neg2 b94) (neg2 b2) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b92 : ¬ v 92 := u5x1 (d4349 v h) b8 b209 (neg2 b137) b205
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b35 : v 35 := u4x0 (d8434 v h) (neg2 b243) b172 b170
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b159 : ¬ v 159 := u10x0 (d8654 v h) b443 b291 b339 b25 b6 b138 (neg2 b137) (neg2 b64) (neg2 b611)
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b99 : ¬ v 99 := u16x0 (d8655 v h) b443 b475 b291 b339 (neg2 b21) b28 b6 b138 b344 b296 b8 (neg2 b29) (neg2 b94) (neg2 b64) (neg2 b611)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d8657 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 137 ∨ ¬ v 64 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b7 : v 7 := u3x2 h.g12.c1037 (neg2 b207) (neg2 b84)
  have b8 : v 8 := u3x2 h.g12.c1038 (neg2 b207) (neg2 b85)
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8658 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 137 ∨ v 38 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b207 : ¬ v 207 := u4x0 (d8657 v h) (neg2 b137) (neg2 b64) (neg2 b611)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x0 h.g13.c1157 (neg2 b64)
  have b205 : ¬ v 205 := u2x0 h.g11.c1019 (neg2 b64)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b36 : v 36 := u7x5 (d6837 v h) b241 b207 b244 b205 b206 b170
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : ¬ v 94 := u6x1 (d8656 v h) (neg2 b36) (neg2 b243) (neg2 b137) b38 (neg2 b611)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d8659 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 6 ∨ ¬ v 16 ∨ v 212 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 135 ∨ v 67 ∨ v 94 ∨ v 170 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b222 : v 222 := u15x1 (d7788 v h) (neg2 b16) b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  exact u2x2 h.g12.c1090 (neg2 b222) (neg2 b86)

theorem d8660 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b32 : v 32 := u3x2 h.g27.c2424 (neg2 b475) (neg2 b382)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d8662 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 62 ∨ v 304 ∨ v 352 ∨ ¬ v 92 ∨ v 507 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8663 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 476 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  exact u2x2 h.g26.c2275 b377 b61

theorem d8664 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 92 ∨ ¬ v 69 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d8665 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 6 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ ¬ v 92 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b10 : ¬ v 10 := u6x1 (d8663 v h) (neg2 b6) (neg2 b476) (neg2 b29) (neg2 b3) (neg2 b611)
  exact u8x8 (d8662 v h) b10 (neg2 b62) b304 b352 (neg2 b92) b507 (neg2 b85) (neg2 b611)

theorem d8666 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 244 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : v 346 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b28 : v 28 := u3x2 h.g21.c1837 (neg2 b346) (neg2 b101)
  have b52 : v 52 := u3x2 h.g12.c1056 (neg2 b209) (neg2 b104)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  exact u4x4 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52) (neg2 b53)

theorem d8667 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 16 ∨ ¬ v 69 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b205 : ¬ v 205 := u3x0 h.g11.c1023 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b6 : v 6 := u4x0 (d8664 v h) (neg2 b92) (neg2 b69) b136
  have b476 : ¬ v 476 := u10x0 (d8665 v h) (neg2 b6) b304 b352 (neg2 b29) (neg2 b92) b507 (neg2 b3) (neg2 b85) (neg2 b611)
  have b346 : ¬ v 346 := u5x0 (d8666 v h) (neg2 b244) (neg2 b29) (neg2 b101) (neg2 b209)
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b298 : v 298 := u6x5 h.g16.c1423 (neg2 b293) b294 b295 b296 b297
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b28 : v 28 := u3x2 h.g17.c1465 (neg2 b298) (neg2 b101)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b44 : v 44 := u3x2 h.g12.c1055 (neg2 b209) (neg2 b103)
  exact u4x4 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d8668 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 28 ∨ ¬ v 244 ∨ ¬ v 209 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b44 : v 44 := u3x2 h.g12.c1055 (neg2 b209) (neg2 b103)
  exact u4x4 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d8669 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 28 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  exact u4x4 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36) (neg2 b39)

theorem d8670 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 297 ∨ v 149 ∨ ¬ v 209 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b297 : v 297 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b20 : v 20 := u3x2 h.g16.c1457 (neg2 b297) (neg2 b93)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 (d8613 v h) (neg2 b20) (neg2 b209) (neg2 b611)
  exact u8x8 (d8603 v h) b22 b17 (neg2 b20) (neg2 b2) b149 (neg2 b209) (neg2 b93) (neg2 b611)

theorem d8671 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 93 ∨ ¬ v 28 ∨ v 119 ∨ ¬ v 2 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b25 : ¬ v 25 := u4x0 h.g5.c423 (neg2 b28) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b94 : v 94 := u11x8 (d8659 v h) b173 (neg2 b6) (neg2 b16) b212 (neg2 b3) (neg2 b2) b135 b67 b170 (neg2 b611)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : ¬ v 30 := u4x1 h.g5.c440 (neg2 b28) (neg2 b36) (neg2 b38)
  exact u2x2 h.g7.c677 (neg2 b117) b30

theorem d8672 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 28 ∨ v 119 ∨ ¬ v 2 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b6 : ¬ v 6 := u10x0 (d8671 v h) b93 (neg2 b28) b119 (neg2 b2) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  exact u5x5 (d8474 v h) b6 b173 b136 b170 b135

theorem d8673 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 173 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b24 : v 24 := u6x3 (d8635 v h) (neg2 b86) (neg2 b173) (neg2 b137) (neg2 b69) (neg2 b611)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d8674 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 476 ∨ v 316 ∨ v 360 ∨ v 312 ∨ ¬ v 28 ∨ ¬ v 209 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b93 : v 93 := u9x0 (d8672 v h) (neg2 b28) b119 (neg2 b2) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b25 : ¬ v 25 := u4x0 h.g5.c423 (neg2 b28) (neg2 b33) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b35 : ¬ v 35 := u7x0 (d8607 v h) (neg2 b3) b8 (neg2 b209) b6 (neg2 b85) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b86 : ¬ v 86 := u7x0 (d8673 v h) (neg2 b173) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c441 (neg2 b28) (neg2 b36) (neg2 b39)
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b575 : v 575 := u5x1 h.g34.c3040 (neg2 b93) b576 b577 b578
  have b17 : ¬ v 17 := u8x5 (d8630 v h) (neg2 b209) (neg2 b30) (neg2 b27) (neg2 b39) b25 (neg2 b69) (neg2 b611)
  exact u2x2 (d8423 v h) (neg2 b575) b17

theorem d8675 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 27 ∨ ¬ v 476 ∨ ¬ v 93 ∨ v 316 ∨ v 360 ∨ v 312 ∨ ¬ v 28 ∨ ¬ v 209 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b25 : ¬ v 25 := u4x0 h.g5.c423 (neg2 b28) (neg2 b33) (neg2 b36)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c441 (neg2 b28) (neg2 b36) (neg2 b39)
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b575 : v 575 := u5x1 h.g34.c3040 (neg2 b93) b576 b577 b578
  have b17 : ¬ v 17 := u8x5 (d8630 v h) (neg2 b209) (neg2 b30) (neg2 b27) (neg2 b39) b25 (neg2 b69) (neg2 b611)
  exact u2x2 (d8423 v h) (neg2 b575) b17

theorem d8676 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u10x10 (d6612 v h) b24 b256 b221 b257 (neg2 b69) (neg2 b73) (neg2 b29) b20 (neg2 b17) (neg2 b93)

theorem d8677 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 223 ∨ v 222 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d8678 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 209 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b346 : ¬ v 346 := u5x0 (d8666 v h) (neg2 b244) (neg2 b29) (neg2 b101) (neg2 b209)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b25 : ¬ v 25 := u4x0 h.g5.c423 (neg2 b28) (neg2 b33) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b312 : ¬ v 312 := u2x0 h.g18.c1565 (neg2 b63)
  have b360 : ¬ v 360 := u2x0 h.g22.c1937 (neg2 b63)
  have b103 : ¬ v 103 := u5x0 (d8668 v h) (neg2 b28) (neg2 b244) (neg2 b209) (neg2 b29)
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b93 : v 93 := u9x0 (d8672 v h) (neg2 b28) b119 (neg2 b2) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b297 : ¬ v 297 := u7x1 (d8670 v h) (neg2 b93) b149 (neg2 b209) (neg2 b2) (neg2 b36) (neg2 b611)
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b86 : ¬ v 86 := u8x0 (d8676 v h) (neg2 b93) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b17 : ¬ v 17 := u7x0 (d8677 v h) b223 b222 (neg2 b16) (neg2 b3) (neg2 b36) (neg2 b611)
  have b20 : ¬ v 20 := u7x2 (d8641 v h) (neg2 b209) b17 b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b6 : v 6 := u13x0 (d8674 v h) (neg2 b476) b316 b360 b312 (neg2 b28) (neg2 b209) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  exact u14x14 (d8675 v h) (neg2 b39) (neg2 b27) (neg2 b476) (neg2 b93) b316 b360 b312 (neg2 b28) (neg2 b209) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)

theorem d8679 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 27 ∨ ¬ v 39 ∨ v 204 ∨ v 202 ∨ ¬ v 244 ∨ ¬ v 209 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b200 : ¬ v 200 := u2x0 h.g11.c990 (neg2 b77)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b201 : ¬ v 201 := u2x0 h.g11.c991 b79
  have b52 : v 52 := u3x2 h.g12.c1056 (neg2 b209) (neg2 b104)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b55 : ¬ v 55 := u4x3 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  exact u6x6 h.g11.c1002 b51 b200 b201 b202 b203 b204

theorem d8680 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 576 ∨ ¬ v 476 ∨ v 204 ∨ v 199 ∨ v 184 ∨ ¬ v 93 ∨ v 202 ∨ v 197 ∨ v 575 ∨ ¬ v 244 ∨ ¬ v 209 ∨ ¬ v 29 ∨ v 135 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b104 : ¬ v 104 := u10x0 (d8679 v h) (neg2 b27) (neg2 b39) b204 b202 (neg2 b244) (neg2 b209) (neg2 b29) (neg2 b36) (neg2 b611)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b311 : v 311 := u2x1 h.g35.c3065 (neg2 b577)
  have b316 : v 316 := u5x3 (d4237 v h) b314 (neg2 b311) b312 b313
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b31 : v 31 := u3x2 h.g18.c1602 (neg2 b316) (neg2 b101)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b198 : v 198 := u6x4 h.g11.c988 b43 b195 b196 b197 b199
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d8681 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 209 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u7x7 (d8607 v h) (neg2 b35) (neg2 b3) b8 (neg2 b209) b6 (neg2 b85) (neg2 b611)

theorem d8682 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 61 ∨ v 298 ∨ v 28 ∨ v 346 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 69 ∨ v 344 ∨ v 296 ∨ v 342 ∨ v 294 ∨ ¬ v 3 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b173 : ¬ v 173 := u7x1 (d8673 v h) (neg2 b86) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b94 : v 94 := u11x8 (d8659 v h) b173 (neg2 b6) (neg2 b16) b212 (neg2 b3) (neg2 b2) b135 b67 b170 (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8683 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 6 ∨ ¬ v 209 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b346 : ¬ v 346 := u5x0 (d8666 v h) (neg2 b244) (neg2 b29) (neg2 b101) (neg2 b209)
  have b28 : ¬ v 28 := u9x0 (d8678 v h) (neg2 b209) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b35 : ¬ v 35 := u6x0 (d8681 v h) (neg2 b209) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b86 : ¬ v 86 := u14x0 (d8682 v h) (neg2 b61) b298 b28 b346 (neg2 b137) (neg2 b16) (neg2 b69) b344 b296 b342 b294 (neg2 b3) (neg2 b611)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b17 : ¬ v 17 := u7x0 (d8677 v h) b223 b222 (neg2 b16) (neg2 b3) (neg2 b36) (neg2 b611)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b20 : ¬ v 20 := u7x2 (d8641 v h) (neg2 b209) b17 b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  exact u18x18 (d8680 v h) (neg2 b39) b576 (neg2 b476) b204 b199 b184 (neg2 b93) b202 b197 b575 (neg2 b244) (neg2 b209) (neg2 b29) b135 (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)

theorem d8684 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 93 ∨ v 149 ∨ ¬ v 209 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 (d8613 v h) (neg2 b20) (neg2 b209) (neg2 b611)
  exact u8x8 (d8603 v h) b22 b17 (neg2 b20) (neg2 b2) b149 (neg2 b209) (neg2 b93) (neg2 b611)

theorem d8685 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b346 : ¬ v 346 := u5x0 (d8666 v h) (neg2 b244) (neg2 b29) (neg2 b101) (neg2 b209)
  have b28 : ¬ v 28 := u9x0 (d8678 v h) (neg2 b209) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b35 : ¬ v 35 := u6x0 (d8681 v h) (neg2 b209) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b86 : ¬ v 86 := u14x0 (d8682 v h) (neg2 b61) b298 b28 b346 (neg2 b137) (neg2 b16) (neg2 b69) b344 b296 b342 b294 (neg2 b3) (neg2 b611)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b297 : ¬ v 297 := u7x1 (d8670 v h) (neg2 b93) b149 (neg2 b209) (neg2 b2) (neg2 b36) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b20 : ¬ v 20 := u7x0 (d8684 v h) (neg2 b93) b149 (neg2 b209) (neg2 b2) (neg2 b36) (neg2 b611)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b6 : v 6 := u6x5 (d5151 v h) b78 b181 b135 b184 b183
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  exact u10x10 (d8683 v h) (neg2 b476) (neg2 b6) (neg2 b209) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)

theorem d8686 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 244 ∨ ¬ v 22 ∨ ¬ v 34 ∨ ¬ v 27 ∨ v 192 ∨ v 118 ∨ ¬ v 29 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b179 : v 179 := u10x2 (d8609 v h) (neg2 b34) (neg2 b6) (neg2 b16) (neg2 b39) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b22) (neg2 b611)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  exact u3x3 h.g13.c1191 (neg2 b244) (neg2 b100) b21

theorem d8687 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 6 ∨ ¬ v 244 ∨ ¬ v 411 ∨ ¬ v 173 ∨ ¬ v 20 ∨ ¬ v 208 ∨ ¬ v 29 ∨ v 475 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b476 : ¬ v 476 := u5x0 (d7213 v h) b443 (neg2 b208) b444 (neg2 b173)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  exact u11x11 (d6317 v h) b28 (neg2 b94) (neg2 b101) b296 b344 b343 b295 b475 b342 b294 b476

theorem d8688 (v : Nat → Prop) (h : Inputs v) : v 149 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : ¬ v 149 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b205 : ¬ v 205 := u3x0 h.g11.c1023 (neg2 b72) b8
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b209 : ¬ v 209 := u8x0 (d8685 v h) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b86 : ¬ v 86 := u8x0 (d8676 v h) (neg2 b93) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b18 : ¬ v 18 := u7x2 (d8646 v h) (neg2 b20) (neg2 b36) (neg2 b173) (neg2 b137) (neg2 b69) (neg2 b611)
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b34 : v 34 := u11x1 (d6595 v h) b78 b149 b159 b158 (neg2 b20) b155 b145 (neg2 b36) b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b244 : v 244 := u4x0 (d8658 v h) (neg2 b137) b38 (neg2 b611)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b6 : ¬ v 6 := u13x0 (d8686 v h) (neg2 b244) (neg2 b22) (neg2 b34) (neg2 b27) b192 b118 (neg2 b29) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b39 : ¬ v 39 := u13x0 (d8687 v h) b6 (neg2 b244) (neg2 b411) (neg2 b173) (neg2 b20) (neg2 b208) (neg2 b29) b475 (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d8689 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b205 : ¬ v 205 := u3x0 h.g11.c1023 (neg2 b72) b8
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b209 : ¬ v 209 := u8x0 (d8685 v h) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b86 : ¬ v 86 := u8x0 (d8676 v h) (neg2 b93) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b149 : v 149 := u9x0 (d8688 v h) (neg2 b93) (neg2 b29) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b23 : ¬ v 23 := u4x2 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b24)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  exact u5x5 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444 (neg2 b173)

theorem d8690 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 69 ∨ v 344 ∨ v 296 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b28 : ¬ v 28 := u9x1 (d8672 v h) b93 b119 (neg2 b2) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b36) (neg2 b611)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  exact u14x14 (d8682 v h) (neg2 b86) (neg2 b61) b298 b28 b346 (neg2 b137) (neg2 b16) (neg2 b69) b344 b296 b342 b294 (neg2 b3) (neg2 b611)

theorem d8691 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 19 ∨ v 316 ∨ v 364 ∨ v 39 ∨ ¬ v 14 ∨ ¬ v 173 ∨ v 575 ∨ v 443 ∨ ¬ v 208 ∨ v 29 ∨ ¬ v 93 ∨ ¬ v 16 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b32 : ¬ v 32 := u4x3 h.g2.c224 (neg2 b14) (neg2 b16) (neg2 b31)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b88 : ¬ v 88 := u11x0 (d6337 v h) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575
  have b262 : v 262 := u6x3 h.g14.c1250 b29 b260 b261 b263 b264
  exact u2x2 h.g14.c1241 (neg2 b262) b88

theorem d8692 (v : Nat → Prop) (h : Inputs v) : v 149 ∨ v 28 ∨ v 39 ∨ ¬ v 244 ∨ ¬ v 20 ∨ v 29 ∨ ¬ v 137 ∨ v 158 ∨ v 148 ∨ v 159 ∨ ¬ v 69 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : ¬ v 149 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b579 : ¬ v 579 := u2x0 h.g35.c3082 b381
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b18 : ¬ v 18 := u7x2 (d8646 v h) (neg2 b20) (neg2 b36) (neg2 b173) (neg2 b137) (neg2 b69) (neg2 b611)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b34 : v 34 := u11x1 (d6595 v h) b78 b149 b159 b158 (neg2 b20) b155 b145 (neg2 b36) b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b411 : v 411 := u4x2 (d8387 v h) (neg2 b34) (neg2 b22) (neg2 b611)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b580 : v 580 := u15x7 (d4986 v h) (neg2 b244) b313 b361 b360 b312 b211 b39 b210 b314 b362 b579 b29 b212 b7
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  exact u3x3 h.g35.c3102 (neg2 b580) (neg2 b62) b28

theorem d8693 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b205 : ¬ v 205 := u3x0 h.g11.c1023 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b194 : ¬ v 194 := u2x0 h.g11.c973 b40
  have b92 : ¬ v 92 := u7x0 (d8667 v h) (neg2 b16) (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b93 : v 93 := u9x0 (d8690 v h) (neg2 b137) (neg2 b16) (neg2 b69) b344 b296 (neg2 b3) (neg2 b36) (neg2 b611)
  have b29 : ¬ v 29 := u8x1 (d8689 v h) (neg2 b93) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b67 : ¬ v 67 := u3x0 h.g7.c609 (neg2 b73) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b476 : ¬ v 476 := u14x0 (d8691 v h) b19 b316 b364 b39 (neg2 b14) (neg2 b173) b575 b443 (neg2 b208) b29 (neg2 b93) (neg2 b16) (neg2 b611)
  have b149 : v 149 := u14x0 (d8692 v h) b28 b39 (neg2 b244) (neg2 b20) b29 (neg2 b137) b158 b148 b159 (neg2 b69) b8 (neg2 b36) (neg2 b611)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  exact u12x12 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344 b475

theorem d8694 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 20 ∨ ¬ v 137 ∨ v 39 ∨ v 158 ∨ v 148 ∨ ¬ v 94 ∨ ¬ v 69 ∨ v 344 ∨ v 296 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b67 : ¬ v 67 := u2x0 h.g7.c606 (neg2 b65)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b149 : v 149 := u14x0 (d8692 v h) b28 b39 (neg2 b244) (neg2 b20) b29 (neg2 b137) b158 b148 b159 (neg2 b69) b8 (neg2 b36) (neg2 b611)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  exact u2x2 h.g29.c2527 b379 b63

theorem d8695 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 63 ∨ v 475 ∨ v 28 ∨ v 19 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 443 ∨ ¬ v 65 ∨ ¬ v 94 ∨ v 8 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d8696 (v : Nat → Prop) (h : Inputs v) : v 99 ∨ v 18 ∨ ¬ v 20 ∨ v 158 ∨ v 148 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : ¬ v 99 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b34 : v 34 := u11x1 (d6595 v h) b78 b149 b159 b158 (neg2 b20) b155 b145 (neg2 b36) b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 (d8387 v h) (neg2 b34) (neg2 b22) b411 (neg2 b611)

theorem d8697 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 173 ∨ ¬ v 20 ∨ ¬ v 137 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b34 : ¬ v 34 := u4x0 (d8387 v h) (neg2 b22) b411 (neg2 b611)
  have b244 : v 244 := u4x0 (d8658 v h) (neg2 b137) b38 (neg2 b611)
  have b159 : v 159 := u8x4 (d8647 v h) b34 (neg2 b22) (neg2 b27) (neg2 b173) (neg2 b137) b38 (neg2 b611)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  exact u2x2 h.g9.c834 (neg2 b159) (neg2 b102)

theorem d8698 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b16 : ¬ v 16 := u6x0 (d8693 v h) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b67 : ¬ v 67 := u2x0 h.g7.c606 (neg2 b65)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b92 : ¬ v 92 := u2x1 h.g12.c1079 (neg2 b218)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b18 : ¬ v 18 := u7x2 (d8646 v h) (neg2 b20) (neg2 b36) (neg2 b173) (neg2 b137) (neg2 b69) (neg2 b611)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b29 : v 29 := u13x0 (d8694 v h) (neg2 b20) (neg2 b137) b39 b158 b148 (neg2 b94) (neg2 b69) b344 b296 (neg2 b3) (neg2 b36) (neg2 b611)
  have b99 : v 99 := u8x0 (d8696 v h) b18 (neg2 b20) b158 b148 b411 (neg2 b36) (neg2 b611)
  have b22 : ¬ v 22 := u8x0 (d8697 v h) (neg2 b27) (neg2 b173) (neg2 b20) (neg2 b137) b411 (neg2 b36) (neg2 b611)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b100 : ¬ v 100 := u2x1 h.g7.c668 (neg2 b114)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b28 : v 28 := u14x3 (d8695 v h) (neg2 b99) (neg2 b63) b475 b19 b6 (neg2 b29) (neg2 b93) b443 (neg2 b65) (neg2 b94) b8 (neg2 b85) (neg2 b611)
  exact u4x4 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35) (neg2 b36)

theorem d8699 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ ¬ v 137 ∨ ¬ v 14 ∨ ¬ v 94 ∨ v 543 ∨ v 411 ∨ v 254 ∨ ¬ v 69 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b35 : ¬ v 35 := u6x0 (d8681 v h) (neg2 b209) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b444 : v 444 := u9x3 (d8350 v h) b412 b544 b6 b443 b4 b543 (neg2 b85) b411
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d8700 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b16 : ¬ v 16 := u6x0 (d8693 v h) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b92 : ¬ v 92 := u2x1 h.g12.c1079 (neg2 b218)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b67 : ¬ v 67 := u2x0 h.g7.c606 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b20 : ¬ v 20 := u6x0 (d8698 v h) (neg2 b69) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b173 : ¬ v 173 := u13x0 (d8699 v h) b20 (neg2 b137) (neg2 b14) (neg2 b94) b543 b411 b254 (neg2 b69) b8 (neg2 b3) (neg2 b85) (neg2 b611)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b290 : ¬ v 290 := u3x0 h.g16.c1405 (neg2 b86) b19
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b27 : v 27 := u12x11 (d6226 v h) (neg2 b101) (neg2 b95) b337 b289 b290 b338 b443 b35 b336 b288 b444
  have b102 : ¬ v 102 := u12x5 (d5708 v h) b35 b19 b444 b336 b288 b339 b291 (neg2 b86) b289 b337 b443
  have b29 : v 29 := u6x0 h.g14.c1250 b260 b261 b262 b263 b264
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u8x8 (d6175 v h) b102 b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)

theorem d8701 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b60 : ¬ v 60 := u2x1 h.g7.c601 (neg2 b67)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b41 : v 41 := u3x2 h.g7.c612 (neg2 b67) (neg2 b76)
  have b49 : v 49 := u3x2 h.g7.c613 (neg2 b67) (neg2 b77)
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  exact u5x5 h.g25.c2230 b8 b423 b424 b425 b426

theorem d8702 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 222 ∨ v 69 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b67 : ¬ v 67 := u4x0 (d8701 v h) b8 (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  exact u7x7 (d8677 v h) (neg2 b17) b223 b222 (neg2 b16) (neg2 b3) (neg2 b36) (neg2 b611)

theorem d8703 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 h.g40.c3565 (neg2 b135)
  have b71 : ¬ v 71 := u2x0 h.g40.c3574 (neg2 b135)
  exact u4x4 (d4999 v h) (neg2 b135) b67 b71 b70

theorem d8704 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b69 : ¬ v 69 := u5x0 (d8700 v h) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b611)
  have b67 : ¬ v 67 := u4x0 (d8701 v h) b8 (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b135 : ¬ v 135 := u2x0 (d8703 v h) b67
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b222 : v 222 := u7x1 (d8702 v h) b135 b69 (neg2 b3) b217 (neg2 b36) (neg2 b611)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b243 : ¬ v 243 := u4x1 (d8434 v h) b35 b172 b170
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b412 : ¬ v 412 := u3x0 h.g24.c2179 (neg2 b64) b12
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d8705 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b3 : ¬ v 3 := u4x0 (d8704 v h) (neg2 b85) (neg2 b36) (neg2 b611)
  have b67 : ¬ v 67 := u3x0 h.g7.c608 (neg2 b72) b3
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b135 : ¬ v 135 := u2x0 (d8703 v h) b67
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d8706 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 69 ∨ v 137 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u3x0 h.g7.c608 (neg2 b72) b3
  have b135 : ¬ v 135 := u2x0 (d8703 v h) b67
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d8707 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b3 : v 3 := u4x0 (d8706 v h) b69 b137 (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b205 : ¬ v 205 := u3x0 h.g11.c1023 (neg2 b72) b8
  have b67 : ¬ v 67 := u4x0 (d8701 v h) b8 (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x0 (d8703 v h) b67
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b25 : ¬ v 25 := u7x0 (d8618 v h) b152 (neg2 b17) (neg2 b39) b154 (neg2 b18) (neg2 b611)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b94 : ¬ v 94 := u3x1 h.g7.c632 (neg2 b70) b25
  have b87 : v 87 := u15x1 (d7911 v h) b94 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b117 : ¬ v 117 := u2x0 h.g7.c676 (neg2 b87)
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b476 : v 476 := u10x9 (d6570 v h) b28 (neg2 b87) b343 b295 (neg2 b101) b345 b297 (neg2 b61) b475
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8709 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b25 : ¬ v 25 := u7x0 (d8618 v h) b152 (neg2 b17) (neg2 b39) b154 (neg2 b18) (neg2 b611)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : ¬ v 16 := u7x3 (d8677 v h) (neg2 b17) b223 b222 (neg2 b3) (neg2 b36) (neg2 b611)
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d8710 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 213 ∨ v 25 ∨ v 87 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b17 : ¬ v 17 := u4x0 (d8709 v h) (neg2 b3) (neg2 b36) (neg2 b611)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b20 : ¬ v 20 := u7x2 (d8641 v h) (neg2 b209) b17 b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b7 : v 7 := u10x8 (d8624 v h) (neg2 b2) b213 (neg2 b93) b149 (neg2 b209) (neg2 b69) b25 (neg2 b18) (neg2 b611)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b27 : ¬ v 27 := u10x4 (d8629 v h) (neg2 b7) (neg2 b18) b20 (neg2 b209) b223 (neg2 b39) b25 (neg2 b69) (neg2 b611)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b444 : v 444 := u9x2 (d6513 v h) b19 (neg2 b61) b443 b575 b20 b475 (neg2 b93) b476
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b408 : v 408 := u5x2 h.g24.c2148 b15 b407 b409 b410
  exact u2x2 h.g24.c2140 (neg2 b408) b59

theorem d8711 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 25 ∨ v 34 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b17 : ¬ v 17 := u4x0 (d8709 v h) (neg2 b3) (neg2 b36) (neg2 b611)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b112 : v 112 := u7x5 (d8615 v h) b17 b34 (neg2 b209) (neg2 b69) b2 (neg2 b611)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b64 : ¬ v 64 := u6x0 (d8583 v h) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b38 : v 38 := u3x2 h.g39.c3433 (neg2 b611) (neg2 b380)
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b31 : ¬ v 31 := u4x1 h.g5.c446 (neg2 b30) (neg2 b38) (neg2 b39)
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d8712 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 87 ∨ v 34 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b17 : ¬ v 17 := u4x0 (d8709 v h) (neg2 b3) (neg2 b36) (neg2 b611)
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b29 : v 29 := u5x4 (d5581 v h) (neg2 b138) b207 b208 b240
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b2 : v 2 := u6x0 (d8711 v h) b25 b34 (neg2 b3) (neg2 b36) (neg2 b611)
  have b20 : ¬ v 20 := u7x2 (d8641 v h) (neg2 b209) b17 b8 (neg2 b93) (neg2 b2) (neg2 b611)
  have b213 : v 213 := u7x1 (d8710 v h) (neg2 b2) b25 b87 (neg2 b3) (neg2 b36) (neg2 b611)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u6x6 h.g14.c1208 b9 b245 b246 b247 b248 b249

theorem d8713 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 39 ∨ v 187 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d8714 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b29 : v 29 := u5x4 (d5581 v h) (neg2 b138) b207 b208 b240
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b556 : ¬ v 556 := u3x0 h.g32.c2845 (neg2 b61) b35
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b17 : ¬ v 17 := u4x0 (d8709 v h) (neg2 b3) (neg2 b36) (neg2 b611)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b25 : ¬ v 25 := u7x0 (d8713 v h) (neg2 b39) b187 b189 (neg2 b3) (neg2 b6) (neg2 b611)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b34 : v 34 := u6x2 (d8712 v h) b25 b87 (neg2 b3) (neg2 b36) (neg2 b611)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b2 : ¬ v 2 := u9x0 (d8380 v h) b87 (neg2 b36) b20 (neg2 b39) b223 (neg2 b18) (neg2 b34) (neg2 b611)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b7 : ¬ v 7 := u8x0 (d8617 v h) (neg2 b39) b179 (neg2 b36) (neg2 b209) (neg2 b84) b2 (neg2 b611)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b5 : ¬ v 5 := u17x0 (d8622 v h) b95 (neg2 b39) b7 (neg2 b13) b8 b189 b154 b304 b352 (neg2 b29) (neg2 b18) (neg2 b173) (neg2 b92) (neg2 b6) (neg2 b69) (neg2 b611)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b27 : v 27 := u13x0 (d8626 v h) (neg2 b92) (neg2 b61) (neg2 b16) b5 b8 (neg2 b209) (neg2 b69) b25 (neg2 b18) (neg2 b39) b7 (neg2 b611)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : ¬ v 22 := u10x8 (d8382 v h) b20 (neg2 b27) b556 (neg2 b39) (neg2 b61) b95 (neg2 b18) (neg2 b34) (neg2 b611)
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d8715 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b22 : ¬ v 22 := u4x1 (d8387 v h) (neg2 b34) b411 (neg2 b611)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b39 : ¬ v 39 := u8x1 (d8617 v h) (neg2 b7) b179 (neg2 b36) (neg2 b209) (neg2 b84) b2 (neg2 b611)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b35 : v 35 := u6x0 h.g11.c974 b190 b191 b192 b193 b194
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d8717 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 25 ∨ v 222 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b20 : ¬ v 20 := u7x0 (d8684 v h) (neg2 b93) b149 (neg2 b209) (neg2 b2) (neg2 b36) (neg2 b611)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b7 : ¬ v 7 := u10x0 (d8629 v h) (neg2 b18) b20 (neg2 b209) (neg2 b27) b223 (neg2 b39) b25 (neg2 b69) (neg2 b611)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b213 : v 213 := u10x1 (d8624 v h) (neg2 b2) (neg2 b93) b149 (neg2 b209) (neg2 b69) b25 (neg2 b18) b7 (neg2 b611)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d8718 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 101 ∨ ¬ v 27 ∨ v 25 ∨ v 222 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b209 : ¬ v 209 := u8x0 (d8717 v h) (neg2 b2) (neg2 b29) (neg2 b27) b25 b222 (neg2 b36) (neg2 b611)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 h.g7.c656 b3 b105 b106 b107 b108 b109

theorem d8719 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 27 ∨ v 25 ∨ v 222 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b2 : ¬ v 2 := u7x0 (d8718 v h) (neg2 b101) (neg2 b27) b25 b222 (neg2 b36) (neg2 b611)
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : v 109 := u6x5 h.g7.c656 b3 b105 b106 b107 b108
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b310 : ¬ v 310 := u3x0 h.g17.c1553 (neg2 b98) b11
  exact u9x9 (d8388 v h) b12 b540 b539 b358 b310 (neg2 b92) (neg2 b84) (neg2 b60) (neg2 b611)

theorem d8720 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ ¬ v 8 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d8721 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 98 ∨ v 333 ∨ v 285 ∨ v 28 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 475 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b476 : v 476 := u12x10 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b7
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b10 : v 10 := u3x2 h.g24.c2178 (neg2 b412) (neg2 b63)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d8722 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b101 : ¬ v 101 := u6x0 (d8719 v h) (neg2 b27) b25 b222 (neg2 b36) (neg2 b611)
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b17 : ¬ v 17 := u6x3 (d8631 v h) (neg2 b36) (neg2 b39) b209 (neg2 b69) (neg2 b611)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b98 : v 98 := u6x0 (d8720 v h) (neg2 b8) b17 (neg2 b20) (neg2 b36) (neg2 b611)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b2 : v 2 := u10x0 (d8721 v h) (neg2 b98) b333 b285 b28 (neg2 b94) (neg2 b27) b475 (neg2 b36) (neg2 b611)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b476 : v 476 := u12x10 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u3x3 h.g39.c3432 (neg2 b611) (neg2 b379) b37

theorem d8723 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 9 ∨ ¬ v 209 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b362 : ¬ v 362 := u3x0 h.g22.c1956 (neg2 b84) b13
  have b314 : ¬ v 314 := u3x0 h.g18.c1584 (neg2 b84) b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1599 (neg2 b98) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1971 (neg2 b98) b13
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  exact u5x5 h.g34.c2999 (neg2 b92) b571 b572 b573 b574

theorem d8724 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 374 ∨ v 375 ∨ ¬ v 7 ∨ v 13 ∨ ¬ v 9 ∨ ¬ v 209 ∨ v 475 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b98 : ¬ v 98 := u5x0 (d8723 v h) (neg2 b9) (neg2 b209) (neg2 b36) (neg2 b611)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b443 : ¬ v 443 := u5x0 (d7328 v h) b411 b412 (neg2 b173) (neg2 b138)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b24)
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  have b575 : v 575 := u9x7 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b19
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d8725 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 9 ∨ v 119 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  exact u6x6 h.g8.c684 b25 b115 b116 b117 b118 b119

theorem d8726 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 9 ∨ v 213 ∨ ¬ v 209 ∨ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b98 : ¬ v 98 := u5x0 (d8723 v h) (neg2 b9) (neg2 b209) (neg2 b36) (neg2 b611)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b10 : ¬ v 10 := u8x0 (d8725 v h) (neg2 b12) (neg2 b9) b119 (neg2 b29) b25 (neg2 b36) (neg2 b611)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b276 : ¬ v 276 := u3x0 h.g15.c1299 (neg2 b72) b3
  have b324 : ¬ v 324 := u3x0 h.g19.c1671 (neg2 b72) b3
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b7 : v 7 := u10x8 (d8624 v h) (neg2 b2) b213 (neg2 b93) b149 (neg2 b209) (neg2 b69) b25 (neg2 b18) (neg2 b611)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u10x10 (d8724 v h) b10 b374 b375 (neg2 b7) b13 (neg2 b9) (neg2 b209) b475 (neg2 b36) (neg2 b611)

theorem d8727 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 27 ∨ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b98 : ¬ v 98 := u5x0 (d8723 v h) (neg2 b9) (neg2 b209) (neg2 b36) (neg2 b611)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b10 : ¬ v 10 := u8x0 (d8725 v h) (neg2 b12) (neg2 b9) b119 (neg2 b29) b25 (neg2 b36) (neg2 b611)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b13 : v 13 := u7x0 (d8726 v h) (neg2 b9) b213 (neg2 b209) b25 (neg2 b36) (neg2 b611)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d8728 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 507 ∨ v 350 ∨ v 302 ∨ v 304 ∨ v 352 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d8729 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 15 ∨ v 350 ∨ v 302 ∨ v 213 ∨ ¬ v 209 ∨ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b10 : v 10 := u8x0 (d8728 v h) b507 b350 b302 b304 b352 (neg2 b36) (neg2 b611)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b149 : v 149 := u10x3 (d8624 v h) (neg2 b2) b213 (neg2 b93) (neg2 b209) (neg2 b69) b25 (neg2 b18) b7 (neg2 b611)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u2x2 h.g9.c807 (neg2 b149) b24

theorem d8730 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 209 ∨ v 222 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b20 : ¬ v 20 := u7x0 (d8684 v h) (neg2 b93) b149 (neg2 b209) (neg2 b2) (neg2 b36) (neg2 b611)
  exact u6x6 h.g12.c1098 b20 b220 b221 b222 b223 b224

theorem d8731 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 87 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b3 : ¬ v 3 := u3x0 (d8714 v h) (neg2 b36) (neg2 b611)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b27 : ¬ v 27 := u5x0 (d8722 v h) b25 b87 (neg2 b36) (neg2 b611)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b9 : ¬ v 9 := u5x0 (d8727 v h) b27 b25 (neg2 b36) (neg2 b611)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b13 : ¬ v 13 := u10x0 (d8729 v h) (neg2 b12) (neg2 b15) b350 b302 b213 (neg2 b209) b25 (neg2 b36) (neg2 b611)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : ¬ v 2 := u6x0 (d8730 v h) (neg2 b15) (neg2 b209) b222 (neg2 b36) (neg2 b611)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b144 : v 144 := u6x5 h.g9.c794 b2 b140 b141 b142 b143
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29) (neg2 b30)

theorem d8732 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b240 : ¬ v 240 := u2x1 h.g40.c3677 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b17 : ¬ v 17 := u7x2 (d8618 v h) (neg2 b25) b152 (neg2 b39) b154 (neg2 b18) (neg2 b611)
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : ¬ v 5 := u16x2 (d8621 v h) (neg2 b25) (neg2 b61) b95 (neg2 b39) b189 b154 b304 b352 (neg2 b29) (neg2 b18) (neg2 b93) (neg2 b92) (neg2 b6) (neg2 b69) (neg2 b611)
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d8733 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 443 ∨ ¬ v 208 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : ¬ v 444 := u4x2 h.g41.c3848 (neg2 b173) (neg2 b208) (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3850 (neg2 b173) (neg2 b208) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3849 (neg2 b173) (neg2 b208) (neg2 b475)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d8734 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u3x0 (d8715 v h) (neg2 b36) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b85 : ¬ v 85 := u3x0 (d8705 v h) (neg2 b36) (neg2 b611)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b244 : v 244 := u3x0 (d8253 v h) b137 (neg2 b69)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x1 h.g40.c3557 (neg2 b69)
  have b170 : ¬ v 170 := u2x1 h.g40.c3597 (neg2 b69)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b205 : ¬ v 205 := u2x1 h.g40.c3637 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b209 : ¬ v 209 := u4x0 (d8732 v h) (neg2 b25) (neg2 b36) (neg2 b611)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b17 : ¬ v 17 := u6x3 (d8631 v h) (neg2 b36) (neg2 b39) b209 (neg2 b69) (neg2 b611)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b98 : v 98 := u6x0 (d8720 v h) (neg2 b8) b17 (neg2 b20) (neg2 b36) (neg2 b611)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b2 : v 2 := u10x0 (d8721 v h) (neg2 b98) b333 b285 b28 (neg2 b94) (neg2 b27) b475 (neg2 b36) (neg2 b611)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b476 : v 476 := u12x10 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b7
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  exact u2x2 h.g29.c2527 b379 b63

theorem d8735 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : v 69 := u3x0 (d8707 v h) (neg2 b36) (neg2 b611)
  have b25 : ¬ v 25 := u3x0 (d8734 v h) (neg2 b36) (neg2 b611)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  exact u4x4 (d8731 v h) b25 b87 (neg2 b36) (neg2 b611)

theorem d8736 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ v 28 ∨ ¬ v 98 ∨ ¬ v 84 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b476 : v 476 := u12x10 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b7
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u3x3 h.g39.c3432 (neg2 b611) (neg2 b379) b37

theorem d8737 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 28 ∨ ¬ v 98 ∨ ¬ v 2 ∨ v 17 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b7 : v 7 := u7x0 (d8736 v h) b29 b28 (neg2 b98) (neg2 b84) b87 (neg2 b611)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d8738 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 183 ∨ v 374 ∨ v 375 ∨ v 257 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 9 ∨ ¬ v 20 ∨ v 182 ∨ v 207 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u3x3 h.g23.c2050 (neg2 b373) (neg2 b61) b5

theorem d8739 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 98 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b29 : v 29 := u8x0 (d8737 v h) b28 (neg2 b98) (neg2 b2) b17 b25 b87 (neg2 b611)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b7 : ¬ v 7 := u12x0 (d8738 v h) b183 b374 b375 b257 (neg2 b3) b5 (neg2 b9) (neg2 b20) b182 b207 (neg2 b611)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  exact u12x12 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 b475 (neg2 b94) b342 b294 b476 b7

theorem d8740 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 291 ∨ v 339 ∨ ¬ v 28 ∨ ¬ v 9 ∨ ¬ v 98 ∨ ¬ v 20 ∨ v 443 ∨ ¬ v 27 ∨ ¬ v 84 ∨ ¬ v 39 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c327 (neg2 b20) (neg2 b28) (neg2 b29)
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d8741 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 291 ∨ v 339 ∨ ¬ v 9 ∨ ¬ v 98 ∨ ¬ v 2 ∨ v 443 ∨ ¬ v 84 ∨ ¬ v 39 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b18 : v 18 := u3x2 h.g26.c2302 (neg2 b444) (neg2 b60)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d8742 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 2 ∨ v 17 ∨ v 443 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b28 : v 28 := u8x0 (d8739 v h) (neg2 b98) (neg2 b2) b17 (neg2 b27) b25 b87 (neg2 b611)
  have b19 : ¬ v 19 := u4x0 h.g3.c322 (neg2 b20) (neg2 b27) (neg2 b28)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b29 : ¬ v 29 := u12x0 (d8740 v h) b291 b339 (neg2 b28) (neg2 b9) (neg2 b98) (neg2 b20) b443 (neg2 b27) (neg2 b84) (neg2 b39) (neg2 b611)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b5 : v 5 := u10x0 (d8741 v h) b291 b339 (neg2 b9) (neg2 b98) (neg2 b2) b443 (neg2 b84) (neg2 b39) (neg2 b611)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c70 (neg2 b5) (neg2 b27) (neg2 b28)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : ¬ v 8 := u6x2 (d6061 v h) b7 (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d8743 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 27 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b8 : ¬ v 8 := u6x2 (d5721 v h) b29 (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  exact u2x2 h.g12.c1081 (neg2 b219) b101

theorem d8744 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 214 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 2 ∨ ¬ v 173 ∨ v 443 ∨ ¬ v 84 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b60 : ¬ v 60 := u14x11 (d8577 v h) (neg2 b30) b344 b296 (neg2 b20) (neg2 b173) b443 b346 b298 (neg2 b208) (neg2 b94) b475 (neg2 b22) (neg2 b611)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u3x3 h.g39.c3429 (neg2 b611) (neg2 b376) b34

theorem d8745 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 2 ∨ v 17 ∨ v 443 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u5x0 (d8566 v h) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b7 : v 7 := u10x0 (d8744 v h) b214 (neg2 b30) (neg2 b22) (neg2 b2) (neg2 b173) b443 (neg2 b84) b87 (neg2 b611)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b34 : ¬ v 34 := u10x0 (d8609 v h) (neg2 b6) b179 (neg2 b16) (neg2 b39) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b22) (neg2 b611)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : v 262 := u6x3 h.g14.c1250 b29 b260 b261 b263 b264
  exact u2x2 h.g14.c1241 (neg2 b262) b88

theorem d8746 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 2 ∨ v 17 ∨ v 443 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u5x0 (d8566 v h) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b5 : ¬ v 5 := u7x0 (d8743 v h) (neg2 b9) (neg2 b3) (neg2 b2) (neg2 b27) b87 (neg2 b611)
  have b29 : v 29 := u11x0 (d8745 v h) (neg2 b9) (neg2 b30) (neg2 b22) (neg2 b2) b17 b443 (neg2 b27) (neg2 b69) b87 (neg2 b611)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u14x14 (d8567 v h) (neg2 b173) (neg2 b6) (neg2 b30) b304 b352 (neg2 b29) b253 (neg2 b94) (neg2 b69) b348 b300 b135 (neg2 b22) (neg2 b611)

theorem d8747 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ v 17 ∨ v 443 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b98 : ¬ v 98 := u8x0 (d8742 v h) (neg2 b2) b17 b443 (neg2 b27) b25 b87 (neg2 b611)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b138 : ¬ v 138 := u5x0 (d8566 v h) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b34 : ¬ v 34 := u13x3 (d8686 v h) (neg2 b6) (neg2 b244) (neg2 b22) (neg2 b27) b192 b118 (neg2 b29) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b8 : v 8 := u15x0 (d8576 v h) (neg2 b20) (neg2 b173) b218 b443 (neg2 b85) b346 b298 (neg2 b208) (neg2 b94) b217 b25 (neg2 b60) (neg2 b22) (neg2 b611)
  exact u14x14 (d8591 v h) (neg2 b6) b340 (neg2 b208) (neg2 b8) (neg2 b173) (neg2 b60) b443 b88 (neg2 b22) (neg2 b2) (neg2 b102) (neg2 b3) (neg2 b84) (neg2 b611)

theorem d8748 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 17 ∨ v 443 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b98 : ¬ v 98 := u8x0 (d8742 v h) (neg2 b2) b17 b443 (neg2 b27) b25 b87 (neg2 b611)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b138 : ¬ v 138 := u5x0 (d8566 v h) (neg2 b93) (neg2 b30) (neg2 b94) (neg2 b22)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b9 : ¬ v 9 := u10x0 (d8746 v h) (neg2 b30) (neg2 b22) (neg2 b2) b17 b443 (neg2 b27) (neg2 b69) b87 (neg2 b611)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b29 : ¬ v 29 := u8x0 (d8747 v h) (neg2 b2) b17 b443 (neg2 b27) b25 b87 (neg2 b611)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b7 : v 7 := u10x0 (d8744 v h) b214 (neg2 b30) (neg2 b22) (neg2 b2) (neg2 b173) b443 (neg2 b84) b87 (neg2 b611)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b10 : v 10 := u9x6 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b9 (neg2 b8)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  exact u12x12 (d5078 v h) (neg2 b74) b304 b352 b351 b303 b302 b350 b29 b349 b301 b507 b508

theorem d8749 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 138 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 27 ∨ ¬ v 84 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b22 : ¬ v 22 := u5x4 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b30) (neg2 b94)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b114 : v 114 := u6x5 h.g7.c670 b17 b110 b111 b112 b113
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  exact u7x7 (d8736 v h) b7 b29 b28 (neg2 b98) (neg2 b84) b87 (neg2 b611)

theorem d8750 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 443 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : ¬ v 2 := u7x0 (d8748 v h) b17 b443 (neg2 b27) b25 b87 (neg2 b611)
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b332 : ¬ v 332 := u3x0 h.g19.c1730 (neg2 b84) b2
  have b284 : ¬ v 284 := u3x0 h.g15.c1358 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b30 : ¬ v 30 := u8x0 (d8749 v h) (neg2 b138) (neg2 b6) b17 (neg2 b27) (neg2 b84) b87 (neg2 b611)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  have b334 : ¬ v 334 := u3x0 h.g19.c1744 (neg2 b98) b2
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b143 : v 143 := u6x4 h.g9.c794 b2 b140 b141 b142 b144
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b64 : ¬ v 64 := u6x0 (d8583 v h) (neg2 b69) b25 (neg2 b22) b411 (neg2 b611)
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b38 : v 38 := u3x2 h.g39.c3433 (neg2 b611) (neg2 b380)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  exact u3x3 h.g23.c2044 (neg2 b372) (neg2 b380) b11

theorem d8751 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 219 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d8752 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 17 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b101 : ¬ v 101 := u2x1 h.g8.c682 (neg2 b119)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b3 : ¬ v 3 := u6x0 (d8751 v h) b219 (neg2 b20) (neg2 b17) b87 (neg2 b611)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u7x7 (d8736 v h) b7 b29 b28 (neg2 b98) (neg2 b84) b87 (neg2 b611)

theorem d8753 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 30 ∨ ¬ v 17 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b109 : v 109 := u6x5 h.g7.c656 b3 b105 b106 b107 b108
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b16 : v 16 := u2x1 h.g7.c655 (neg2 b109)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b22 : ¬ v 22 := u5x4 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b30) (neg2 b94)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u7x7 (d8736 v h) b7 b29 b28 (neg2 b98) (neg2 b84) b87 (neg2 b611)

theorem d8754 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 173 ∨ v 259 ∨ v 224 ∨ v 149 ∨ ¬ v 137 ∨ v 148 ∨ ¬ v 17 ∨ ¬ v 69 ∨ v 95 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b21 : v 21 := u6x0 h.g14.c1236 b255 b256 b257 b258 b259
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u11x11 (d8636 v h) (neg2 b17) b257 (neg2 b21) b95 b9 (neg2 b18) (neg2 b173) (neg2 b137) b224 (neg2 b69) (neg2 b611)

theorem d8755 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 27 ∨ v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b119 : ¬ v 119 := u6x0 (d8752 v h) (neg2 b17) (neg2 b27) (neg2 b69) b87 (neg2 b611)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b8 : ¬ v 8 := u7x0 (d8753 v h) (neg2 b30) (neg2 b17) (neg2 b27) (neg2 b69) b87 (neg2 b611)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b219 : v 219 := u6x1 (d8751 v h) (neg2 b3) (neg2 b20) (neg2 b17) b87 (neg2 b611)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b99 : ¬ v 99 := u2x1 h.g12.c1082 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b173 : v 173 := u9x0 (d8633 v h) b259 b248 (neg2 b16) (neg2 b2) b67 b258 (neg2 b69) (neg2 b611)
  have b86 : ¬ v 86 := u7x0 (d8673 v h) (neg2 b173) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b22 : v 22 := u11x0 (d8754 v h) (neg2 b173) b259 b224 b149 (neg2 b137) b148 (neg2 b17) (neg2 b69) b95 (neg2 b611)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b34 : v 34 := u8x0 (d8647 v h) (neg2 b22) (neg2 b27) (neg2 b173) b159 (neg2 b137) b38 (neg2 b611)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b6 : ¬ v 6 := u13x0 (d8686 v h) (neg2 b244) (neg2 b22) (neg2 b34) (neg2 b27) b192 b118 (neg2 b29) (neg2 b137) (neg2 b16) (neg2 b69) (neg2 b3) (neg2 b611)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u6x6 (d5151 v h) b78 b181 b135 b184 b183 b6

theorem d8756 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 25 ∨ ¬ v 611 ∨ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u5x0 (d8755 v h) (neg2 b27) b25 b87 (neg2 b611)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  exact u6x6 (d8750 v h) b17 b443 (neg2 b27) b25 b87 (neg2 b611)

theorem d8757 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b27 : ¬ v 27 := u4x0 (d8756 v h) b25 (neg2 b611) b87
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x3 (d8494 v h) (neg2 b62) b36 b27
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : ¬ v 61 := u14x3 (d8619 v h) b25 b540 b373 (neg2 b5) b248 b1 b7 b8 (neg2 b29) b218 (neg2 b6) (neg2 b69) (neg2 b611)
  exact u2x2 h.g26.c2275 b377 b61

theorem d8758 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x3 (d8494 v h) (neg2 b62) b36 b27
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b5 : v 5 := u4x3 (d8177 v h) b58 b173 b67
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b18 : v 18 := u4x3 (d5775 v h) (neg2 b172) b136 b135
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b69 : v 69 := u3x1 (d4088 v h) b378 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b412 : v 412 := u12x9 (d5811 v h) b34 (neg2 b102) b332 b284 (neg2 b94) b330 b282 b283 b331 b411 b26
  exact u3x3 h.g24.c2177 (neg2 b412) (neg2 b62) b8

theorem d8759 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x0 (d8758 v h) b87 (neg2 b611)
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b219 : v 219 := u6x1 (d8751 v h) (neg2 b3) (neg2 b20) (neg2 b17) b87 (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b184 : v 184 := u6x3 (d5151 v h) b78 b181 b135 b183 b6
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  exact u3x3 h.g13.c1191 (neg2 b244) (neg2 b100) b21

theorem d8760 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 94 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b18 : ¬ v 18 := u4x1 h.g3.c309 (neg2 b17) (neg2 b25) (neg2 b26)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g9.c769 (neg2 b138) (neg2 b93) b18

theorem d8761 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b138 : ¬ v 138 := u5x0 (d8760 v h) (neg2 b17) (neg2 b25) (neg2 b94) b170
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u6x0 (d8632 v h) (neg2 b39) b209 (neg2 b17) (neg2 b69) (neg2 b611)
  exact u5x5 (d8759 v h) (neg2 b3) (neg2 b20) (neg2 b17) b87 (neg2 b611)

theorem d8762 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 334 ∨ v 286 ∨ v 18 ∨ v 412 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b411 : v 411 := u13x9 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b135 b4 b6
  exact u2x2 h.g24.c2158 (neg2 b411) b376

theorem d8763 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 137 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b17 : ¬ v 17 := u3x0 (d8761 v h) b87 (neg2 b611)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b27 : v 27 := u3x0 (d8758 v h) b87 (neg2 b611)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b184 : v 184 := u6x3 (d5151 v h) b78 b181 b135 b183 b6
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b26 : ¬ v 26 := u9x0 (d8762 v h) b334 b286 b18 b412 b6 (neg2 b3) (neg2 b25) (neg2 b611)
  have b29 : ¬ v 29 := u10x6 (d6592 v h) b78 (neg2 b21) b26 b149 b154 b153 (neg2 b61) b148 b18
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b9 : ¬ v 9 := u10x0 (d8746 v h) (neg2 b30) (neg2 b22) (neg2 b2) b17 b443 (neg2 b27) (neg2 b69) b87 (neg2 b611)
  have b7 : v 7 := u10x0 (d8744 v h) b214 (neg2 b30) (neg2 b22) (neg2 b2) (neg2 b173) b443 (neg2 b84) b87 (neg2 b611)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b10 : v 10 := u9x6 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b9 (neg2 b8)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d8764 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u3x0 (d8761 v h) b87 (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b27 : v 27 := u3x0 (d8758 v h) b87 (neg2 b611)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x4 h.g12.c1112 b36 b225 b226 b227 b229
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x3 (d5151 v h) b78 b181 b135 b183 b6
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b18 : v 18 := u4x0 (d8763 v h) (neg2 b137) b87 (neg2 b611)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b257 : v 257 := u13x2 (d8638 v h) b36 (neg2 b22) (neg2 b21) b95 b9 (neg2 b18) b192 (neg2 b173) (neg2 b137) b443 (neg2 b69) (neg2 b611)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b320 : ¬ v 320 := u3x0 h.g18.c1634 (neg2 b88) b40
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b368 : ¬ v 368 := u3x0 h.g22.c2006 (neg2 b88) b40
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b411 : v 411 := u15x13 (d8384 v h) (neg2 b25) (neg2 b94) (neg2 b20) (neg2 b27) (neg2 b39) (neg2 b61) (neg2 b69) b139 b330 b282 b135 (neg2 b18) (neg2 b34) (neg2 b611)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  exact u3x3 h.g38.c3361 (neg2 b604) (neg2 b65) b23

theorem d8766 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b137 : ¬ v 137 := u3x0 (d8764 v h) b87 (neg2 b611)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : ¬ v 17 := u3x0 (d8761 v h) b87 (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b27 : v 27 := u3x0 (d8758 v h) b87 (neg2 b611)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d8767 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b508 : ¬ v 508 := u2x0 (d8334 v h) (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b209 : ¬ v 209 := u3x0 h.g12.c1054 (neg2 b102) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b25 : v 25 := u3x0 (d8757 v h) b87 (neg2 b611)
  have b27 : v 27 := u3x0 (d8758 v h) b87 (neg2 b611)
  have b17 : ¬ v 17 := u3x0 (d8761 v h) b87 (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u3x0 (d8764 v h) b87 (neg2 b611)
  have b6 : v 6 := u4x3 (d5085 v h) b136 b137 b135
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b30 : ¬ v 30 := u8x0 (d8749 v h) (neg2 b138) (neg2 b6) b17 (neg2 b27) (neg2 b84) b87 (neg2 b611)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b32 : ¬ v 32 := u3x0 (d8766 v h) b87 (neg2 b611)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b29 : v 29 := u6x0 h.g14.c1250 b260 b261 b262 b263 b264
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d8768 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 412 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b63 : ¬ v 63 := u3x1 h.g24.c2178 (neg2 b412) b10
  exact u2x2 h.g29.c2527 b379 b63

theorem d8769 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 18 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b296 : ¬ v 296 := u3x0 h.g16.c1451 (neg2 b87) b28
  have b344 : ¬ v 344 := u3x0 h.g20.c1823 (neg2 b87) b28
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  have b414 : ¬ v 414 := u4x2 h.g41.c3772 (neg2 b138) (neg2 b208) (neg2 b476)
  have b413 : ¬ v 413 := u4x2 h.g41.c3771 (neg2 b138) (neg2 b208) (neg2 b476)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b29 : ¬ v 29 := u6x0 (d8768 v h) (neg2 b412) (neg2 b25) (neg2 b6) (neg2 b27) (neg2 b611)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d8770 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u3x3 h.g9.c770 (neg2 b138) (neg2 b94) b26

theorem d8771 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 25 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b69 : ¬ v 69 := u3x0 h.g7.c625 (neg2 b87) b25
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d8772 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b69 : ¬ v 69 := u3x0 h.g7.c625 (neg2 b87) b25
  have b172 : ¬ v 172 := u3x2 (d4088 v h) b378 b69
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b208 : ¬ v 208 := u3x0 (d8771 v h) b25 (neg2 b611)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u7x7 (d6042 v h) b207 b208 b36 b206 b241 b205 b170

theorem d8773 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 18 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b26 : v 26 := u2x0 (d8770 v h) (neg2 b611)
  have b25 : v 25 := u2x0 (d8772 v h) (neg2 b611)
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g38.c3423 (neg2 b611)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b6 : ¬ v 6 := u5x1 (d8769 v h) b17 (neg2 b27) (neg2 b18) (neg2 b611)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b9 : v 9 := u14x12 (d6271 v h) b95 b263 b255 b245 b88 b260 (neg2 b26) b261 b256 b246 b257 (neg2 b18) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u8x2 (d8644 v h) (neg2 b26) (neg2 b9) b263 b262 (neg2 b18) (neg2 b2) (neg2 b611)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d8774 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b611 : v 611 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u2x0 (d8772 v h) (neg2 b611)
  have b26 : v 26 := u2x0 (d8770 v h) (neg2 b611)
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b172 : ¬ v 172 := u4x0 (d8371 v h) b67 b17 b68
  have b27 : ¬ v 27 := u3x0 (d8773 v h) (neg2 b18) (neg2 b611)
  exact u4x4 (d8494 v h) (neg2 b62) b36 b27 b172

theorem d8775 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 := by
  apply Classical.byContradiction
  intro rejected
  have b611 : v 611 := Classical.byContradiction (fun z => rejected z)
  have b58 : ¬ v 58 := u2x1 h.g38.c3421 (neg2 b611)
  have b78 : ¬ v 78 := u2x1 h.g38.c3422 (neg2 b611)
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b81 : ¬ v 81 := u2x1 h.g38.c3425 (neg2 b611)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b83 : ¬ v 83 := u2x1 h.g39.c3427 (neg2 b611)
  have b33 : v 33 := u2x1 (d8438 v h) (neg2 b611)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b36 : ¬ v 36 := u2x0 (d8735 v h) (neg2 b611)
  have b378 : ¬ v 378 := u3x1 h.g39.c3431 (neg2 b611) b36
  have b205 : ¬ v 205 := u3x0 h.g11.c1025 (neg2 b75) b36
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b87 : v 87 := u2x0 (d8767 v h) (neg2 b611)
  have b26 : v 26 := u2x0 (d8770 v h) (neg2 b611)
  have b25 : v 25 := u2x0 (d8772 v h) (neg2 b611)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b376 : ¬ v 376 := u3x1 h.g39.c3429 (neg2 b611) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b18 : ¬ v 18 := u2x0 (d8774 v h) (neg2 b611)
  have b172 : ¬ v 172 := u4x0 (d5775 v h) b136 b135 b18
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b377 : ¬ v 377 := u3x1 h.g39.c3430 (neg2 b611) b35
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b4 : ¬ v 4 := u4x1 (d7132 v h) (neg2 b87) (neg2 b69) (neg2 b137)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  exact u13x13 (d5153 v h) b136 b286 b334 b330 b282 b18 b283 b331 b412 b411 b135 b4 b6

theorem d8780 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 507 ∨ v 40 ∨ v 34 ∨ v 612 ∨ v 508 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : ¬ v 365 := u3x1 h.g29.c2575 (neg2 b510) b40
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d8799 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 25 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d8813 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 283 ∨ v 10 ∨ v 4 ∨ ¬ v 173 ∨ ¬ v 29 ∨ ¬ v 61 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : v 283 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g15.c1350 (neg2 b283)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b507 : ¬ v 507 := u2x0 h.g29.c2542 (neg2 b82)
  have b475 : ¬ v 475 := u2x0 h.g27.c2416 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b420 : ¬ v 420 := u2x0 h.g25.c2212 (neg2 b61)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b244 : ¬ v 244 := u5x1 (d6651 v h) (neg2 b508) (neg2 b209) b475 b476
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d8814 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 10 ∨ v 4 ∨ v 136 ∨ ¬ v 29 ∨ ¬ v 61 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b283 : v 283 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b173 : v 173 := u5x1 (d8474 v h) b6 b136 b170 b135
  have b412 : ¬ v 412 := u3x0 h.g24.c2176 (neg2 b61) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b420 : ¬ v 420 := u2x0 h.g25.c2212 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b60 : ¬ v 60 := u2x1 h.g15.c1350 (neg2 b283)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b475 : ¬ v 475 := u2x0 h.g27.c2416 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b507 : ¬ v 507 := u2x0 h.g29.c2542 (neg2 b82)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b546 : ¬ v 546 := u8x0 (d8813 v h) (neg2 b283) b10 b4 (neg2 b173) (neg2 b29) (neg2 b61) b6
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b281 : ¬ v 281 := u3x1 h.g31.c2729 (neg2 b545) b4
  have b299 : ¬ v 299 := u3x1 h.g31.c2732 (neg2 b545) b10
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b244 : ¬ v 244 := u5x1 (d6651 v h) (neg2 b508) (neg2 b209) b475 b476
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d8910 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 335 ∨ ¬ v 329 ∨ ¬ v 42 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d8943 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 3 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr z))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  exact u3x3 h.g7.c616 (neg2 b68) (neg2 b78) b3

theorem d8959 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 619 ∨ ¬ v 104 ∨ ¬ v 61 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b621 : ¬ v 621 := u3x0 h.g40.c3530 (neg2 b287) b51
  exact u4x4 (d4247 v h) (neg2 b104) b621 b619 b620

theorem d8967 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 138 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b206 : ¬ v 206 := u2x0 (d8511 v h) b170
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b10 : v 10 := u3x2 h.g13.c1183 (neg2 b243) (neg2 b92)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d8977 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 173 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d8511 v h) b170
  have b205 : ¬ v 205 := u2x0 h.g11.c1016 (neg2 b61)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : ¬ v 29 := u4x1 h.g5.c491 (neg2 b27) (neg2 b51) (neg2 b53)
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d8994 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 538 ∨ ¬ v 16 ∨ v 299 ∨ v 514 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b349 : v 349 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b63 : ¬ v 63 := u2x1 h.g21.c1857 (neg2 b349)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b536 : ¬ v 536 := u2x0 h.g30.c2644 b63
  have b535 : ¬ v 535 := u2x0 h.g30.c2643 (neg2 b382)
  have b33 : v 33 := u4x2 (d8441 v h) b512 b513 b514
  have b40 : v 40 := u5x0 h.g30.c2652 b535 b536 b537 b538
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d8995 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 612 ∨ v 40 ∨ v 367 ∨ v 319 ∨ v 24 ∨ v 21 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b257 : v 257 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b240 : ¬ v 240 := u2x0 h.g13.c1154 (neg2 b61)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b86 : ¬ v 86 := u2x1 h.g14.c1228 (neg2 b257)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b320 : ¬ v 320 := u3x0 h.g18.c1634 (neg2 b88) b40
  have b368 : ¬ v 368 := u3x0 h.g22.c2006 (neg2 b88) b40
  exact u14x14 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21

theorem d9005 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 81 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 5 ∨ v 252 ∨ v 247 ∨ v 257 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b9 : v 9 := u11x9 (d6906 v h) b102 b21 b256 b246 b247 b257 b255 b245 (neg2 b18) (neg2 b2)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d9016 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ v 37 ∨ v 35 ∨ v 24 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 63 ∨ v 521 ∨ v 21 ∨ ¬ v 17 ∨ v 247 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 86 ∨ v 252 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b518 : v 518 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b519 : v 519 := u5x1 h.g30.c2608 b35 b520 b521 b522
  have b377 : ¬ v 377 := u2x1 h.g30.c2599 (neg2 b519)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b317 : ¬ v 317 := u3x1 h.g32.c2775 (neg2 b549) b24
  exact u2x2 h.g39.c3444 (neg2 b613) b317

theorem d9018 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 49 ∨ ¬ v 347 ∨ v 33 ∨ ¬ v 18 ∨ v 259 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 172 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b350 : ¬ v 350 := u3x0 h.g21.c1867 (neg2 b86) b21
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b139 : ¬ v 139 := u2x0 h.g41.c3736 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b271 : ¬ v 271 := u2x0 h.g14.c1267 b81
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b270 : ¬ v 270 := u2x0 h.g14.c1266 (neg2 b77)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b55 : ¬ v 55 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b49)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b273 : ¬ v 273 := u2x0 h.g14.c1274 b55
  have b102 : v 102 := u11x0 (d6906 v h) b21 b256 b246 b247 b257 b255 b245 (neg2 b18) b9 (neg2 b2)
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b274 : v 274 := u6x5 h.g14.c1278 b53 b270 b271 b272 b273
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b104 : ¬ v 104 := u2x1 h.g14.c1276 (neg2 b274)
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b351 : v 351 := u6x4 h.g21.c1840 (neg2 b347) b348 b349 b350 b352
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b37 : v 37 := u3x2 h.g21.c1876 (neg2 b351) (neg2 b95)
  exact u4x4 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d9037 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 138 ∨ ¬ v 78 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b136 : ¬ v 136 := u3x0 (d8943 v h) b3 b67
  have b68 : ¬ v 68 := u3x0 h.g7.c616 (neg2 b78) b3
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d9041 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

end Cached8101.AsymSevenEight
