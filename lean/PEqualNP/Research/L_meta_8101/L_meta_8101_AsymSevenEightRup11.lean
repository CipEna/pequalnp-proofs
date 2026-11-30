import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup10

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d7574 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 257 ∨ ¬ v 18 ∨ ¬ v 15 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u8x0 (d7573 v h) b24 (neg2 b2) (neg2 b18) b16 (neg2 b91) (neg2 b29) b371
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b20 : ¬ v 20 := u4x1 (d6945 v h) b173 (neg2 b29) b371
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b7 : ¬ v 7 := u12x0 (d6973 v h) (neg2 b3) b217 (neg2 b2) b222 (neg2 b17) (neg2 b5) (neg2 b6) b219 b224 (neg2 b18) b371
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u10x10 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 (neg2 b36) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d7575 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 91 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : ¬ v 138 := u3x0 h.g9.c768 (neg2 b91) b2
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d7576 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 15 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b257 : v 257 := u7x1 (d7574 v h) (neg2 b2) (neg2 b18) (neg2 b15) (neg2 b91) (neg2 b29) b371
  have b21 : ¬ v 21 := u8x0 (d7573 v h) b24 (neg2 b2) (neg2 b18) b16 (neg2 b91) (neg2 b29) b371
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b10 : v 10 := u15x11 (d5960 v h) (neg2 b15) b256 b251 b255 (neg2 b17) b253 b258 b250 b21 (neg2 b18) (neg2 b6) (neg2 b5) (neg2 b3) (neg2 b2)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u10x10 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 (neg2 b36) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d7577 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 475 ∨ ¬ v 507 ∨ ¬ v 31 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g29.c2548 (neg2 b507) (neg2 b380)
  have b30 : v 30 := u3x2 h.g27.c2422 (neg2 b475) (neg2 b380)
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d7578 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 567 ∨ v 314 ∨ v 362 ∨ v 14 ∨ ¬ v 91 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b316 : ¬ v 316 := u3x0 h.g18.c1600 (neg2 b99) b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1972 (neg2 b99) b14
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d7579 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b18 : ¬ v 18 := u5x0 (d7576 v h) (neg2 b15) (neg2 b91) (neg2 b29) b371
  have b172 : ¬ v 172 := u4x0 (d4372 v h) (neg2 b59) b135 b18
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b243 : ¬ v 243 := u5x0 (d4230 v h) b172 b35 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b209 : v 209 := u7x3 (d7263 v h) (neg2 b173) (neg2 b29) b254 b252 b35 b371
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b323 : ¬ v 323 := u7x1 (d4624 v h) b1 b325 (neg2 b84) b328 b324 (neg2 b91)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b507 : v 507 := u4x0 h.g29.c2535 b508 b509 b510
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : v 475 := u5x2 (d7081 v h) (neg2 b507) b476 (neg2 b209) (neg2 b244)
  have b567 : ¬ v 567 := u3x0 h.g34.c2971 (neg2 b379) b9
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b380 : ¬ v 380 := u5x0 (d7577 v h) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b99 : ¬ v 99 := u7x0 (d7578 v h) b567 b314 b362 b14 (neg2 b91) b371
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b24 : ¬ v 24 := u4x3 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b21 : v 21 := u14x13 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  exact u12x12 (d7571 v h) b17 b247 b252 b217 b71 b9 (neg2 b21) b224 b219 (neg2 b5) (neg2 b29) b371

theorem d7580 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b247 : v 247 := u6x3 h.g14.c1208 b9 b245 b246 b248 b249
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b122 : ¬ v 122 := u2x0 h.g8.c690 (neg2 b88)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b326 : ¬ v 326 := u3x0 h.g19.c1689 (neg2 b88) b33
  have b278 : ¬ v 278 := u3x0 h.g15.c1317 (neg2 b88) b33
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b507 : v 507 := u12x1 (d6878 v h) (neg2 b88) b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b443 : ¬ v 443 := u4x3 h.g40.c3608 (neg2 b70) (neg2 b173) (neg2 b373)
  have b475 : v 475 := u5x2 (d7081 v h) (neg2 b507) b476 (neg2 b209) (neg2 b244)
  have b444 : v 444 := u11x10 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288
  have b380 : ¬ v 380 := u5x0 (d7577 v h) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  exact u2x2 h.g30.c2653 b380 b64

theorem d7581 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b247 : v 247 := u6x3 h.g14.c1208 b9 b245 b246 b248 b249
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b122 : ¬ v 122 := u2x0 h.g8.c690 (neg2 b88)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b326 : ¬ v 326 := u3x0 h.g19.c1689 (neg2 b88) b33
  have b278 : ¬ v 278 := u3x0 h.g15.c1317 (neg2 b88) b33
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b208 : ¬ v 208 := u6x5 (d4916 v h) b33 (neg2 b88) b124 b371 (neg2 b59)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b507 : v 507 := u12x1 (d6878 v h) (neg2 b88) b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b443 : ¬ v 443 := u4x3 h.g40.c3608 (neg2 b70) (neg2 b173) (neg2 b373)
  have b476 : ¬ v 476 := u4x2 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b507)
  have b475 : v 475 := u5x2 (d7081 v h) (neg2 b507) b476 (neg2 b209) (neg2 b244)
  have b444 : v 444 := u11x10 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288
  have b380 : ¬ v 380 := u5x0 (d7577 v h) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  exact u2x2 h.g30.c2653 b380 b64

theorem d7582 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 209 ∨ ¬ v 193 ∨ v 27 ∨ ¬ v 9 ∨ v 10 ∨ ¬ v 31 ∨ v 321 ∨ v 369 ∨ v 15 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 213 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b476 : ¬ v 476 := u4x2 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b507)
  have b475 : v 475 := u5x2 (d7081 v h) (neg2 b507) b476 (neg2 b209) (neg2 b244)
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b380 : ¬ v 380 := u5x0 (d7577 v h) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b84 : ¬ v 84 := u8x0 (d6937 v h) b607 b369 b321 (neg2 b101) b15 b608 b371
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b172 : ¬ v 172 := u3x2 (d4104 v h) (neg2 b59) b69
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b88 : v 88 := u10x0 (d6434 v h) b251 b95 b21 b255 b250 (neg2 b17) b256 b10 (neg2 b3)
  have b444 : v 444 := u15x0 (d7509 v h) b443 (neg2 b101) (neg2 b88) (neg2 b39) (neg2 b102) b339 b291 b213 (neg2 b3) b117 b214 (neg2 b5) (neg2 b93) b371
  have b414 : ¬ v 414 := u4x2 h.g41.c3732 (neg2 b138) (neg2 b173) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3731 (neg2 b138) (neg2 b173) (neg2 b444)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u3x3 h.g24.c2179 (neg2 b412) (neg2 b64) b12

theorem d7583 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 507 ∨ v 37 ∨ v 95 ∨ ¬ v 93 ∨ ¬ v 9 ∨ v 10 ∨ ¬ v 2 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  exact u10x10 (d6434 v h) b88 b251 b95 b21 b255 b250 (neg2 b17) b256 b10 (neg2 b3)

theorem d7584 (v : Nat → Prop) (h : Inputs v) : v 380 ∨ v 401 ∨ v 402 ∨ ¬ v 84 ∨ ¬ v 101 ∨ v 154 ∨ v 26 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : ¬ v 380 := fun z => rejected (Or.inl z)
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inl z))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b400 : ¬ v 400 := u2x0 h.g24.c2119 (neg2 b64)
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : ¬ v 92 := u8x6 (d7321 v h) b12 b358 b310 b539 b540 (neg2 b84) b371
  exact u2x2 h.g9.c816 (neg2 b153) b92

theorem d7585 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 37 ∨ ¬ v 193 ∨ v 26 ∨ v 27 ∨ ¬ v 9 ∨ v 10 ∨ ¬ v 31 ∨ v 15 ∨ ¬ v 91 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b321 : ¬ v 321 := u3x0 h.g18.c1637 (neg2 b91) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2009 (neg2 b91) b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b507 : ¬ v 507 := u14x0 (d7582 v h) (neg2 b209) (neg2 b193) b27 (neg2 b9) b10 (neg2 b31) b321 b369 b15 (neg2 b2) (neg2 b5) b213 b371
  have b69 : v 69 := u9x0 (d7583 v h) b507 b37 b95 (neg2 b93) (neg2 b9) b10 (neg2 b2) b371
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b323 : ¬ v 323 := u7x1 (d4624 v h) b1 b325 (neg2 b84) b328 b324 (neg2 b91)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b607 : v 607 := u8x1 (d6937 v h) (neg2 b84) b369 b321 (neg2 b101) b15 b608 b371
  have b20 : v 20 := u7x6 (d7308 v h) (neg2 b607) b26 (neg2 b2) (neg2 b5) b28 b27
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  exact u14x14 (d7403 v h) b18 b540 b304 b352 b213 b214 (neg2 b16) b21 b149 b10 (neg2 b102) (neg2 b93) (neg2 b20) b371

theorem d7586 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b9 : v 9 := u5x0 (d7581 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u5x0 (d7580 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b209 : ¬ v 209 := u11x0 (d7585 v h) b37 (neg2 b193) b26 b27 (neg2 b9) b10 (neg2 b31) b15 (neg2 b91) b371
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b172 : ¬ v 172 := u6x0 (d6946 v h) (neg2 b6) (neg2 b20) (neg2 b29) (neg2 b208) b371
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d7587 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 332 ∨ v 284 ∨ v 411 ∨ ¬ v 84 ∨ v 607 ∨ ¬ v 94 ∨ v 26 ∨ v 321 ∨ v 369 ∨ v 15 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b608 : v 608 := u8x6 (d6937 v h) (neg2 b84) b607 b369 b321 (neg2 b101) b15 b371
  have b412 : v 412 := u12x8 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b411 b330 b282
  have b60 : ¬ v 60 := u3x1 h.g38.c3397 (neg2 b608) b26
  exact u2x2 h.g24.c2173 (neg2 b412) b60

theorem d7588 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ ¬ v 9 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b321 : ¬ v 321 := u3x0 h.g18.c1637 (neg2 b91) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2009 (neg2 b91) b15
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b20 : ¬ v 20 := u4x1 (d6945 v h) b173 (neg2 b29) b371
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b607 : ¬ v 607 := u7x0 (d7308 v h) b26 (neg2 b2) (neg2 b5) b28 b27 b20
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u4x0 (d6998 v h) (neg2 b69) (neg2 b137) b372
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b101 : ¬ v 101 := u12x0 (d7587 v h) b332 b284 b411 (neg2 b84) b607 (neg2 b94) b26 b321 b369 b15 b371
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  exact u12x12 (d6973 v h) (neg2 b7) (neg2 b3) b217 (neg2 b2) b222 (neg2 b17) (neg2 b5) (neg2 b6) b219 b224 (neg2 b18) b371

theorem d7590 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b209 : v 209 := u5x0 (d7588 v h) (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b321 : ¬ v 321 := u3x0 h.g18.c1637 (neg2 b91) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2009 (neg2 b91) b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b323 : ¬ v 323 := u7x1 (d4624 v h) b1 b325 (neg2 b84) b328 b324 (neg2 b91)
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b607 : ¬ v 607 := u7x0 (d7308 v h) b26 (neg2 b2) (neg2 b5) b28 b27 b20
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  exact u2x2 h.g38.c3394 (neg2 b608) b66

theorem d7591 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b193 : ¬ v 193 := u5x0 (d7586 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b9 : v 9 := u5x0 (d7581 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b209 : v 209 := u5x0 (d7588 v h) (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b84 : ¬ v 84 := u6x0 (d7590 v h) b20 (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b172 : ¬ v 172 := u3x2 (d4104 v h) (neg2 b59) b69
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b95 : ¬ v 95 := u3x1 h.g7.c633 (neg2 b70) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b16 : ¬ v 16 := u7x3 (d7306 v h) (neg2 b86) b20 (neg2 b3) (neg2 b93) b71 b371
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d7592 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b9 : v 9 := u5x0 (d7581 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b193 : ¬ v 193 := u5x0 (d7586 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b209 : v 209 := u5x0 (d7588 v h) (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b147 : ¬ v 147 := u2x0 h.g9.c800 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b20 : v 20 := u5x0 (d7591 v h) (neg2 b31) (neg2 b91) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u13x13 (d7402 v h) (neg2 b18) b143 (neg2 b3) b213 b214 (neg2 b16) b21 b144 b124 b71 (neg2 b93) (neg2 b20) b371

theorem d7593 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ v 147 ∨ v 149 ∨ ¬ v 2 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  exact u2x2 h.g9.c803 (neg2 b148) (neg2 b93)

theorem d7594 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b31 : ¬ v 31 := u4x0 (d7592 v h) (neg2 b91) (neg2 b29) b371
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b209 : v 209 := u5x0 (d7588 v h) (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b99 : ¬ v 99 := u3x1 h.g12.c1052 (neg2 b209) b8
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b147 : ¬ v 147 := u2x0 h.g9.c800 (neg2 b86)
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b20 : ¬ v 20 := u7x0 (d7593 v h) (neg2 b7) b147 b149 (neg2 b2) (neg2 b29) b371
  have b84 : ¬ v 84 := u6x0 (d7590 v h) b20 (neg2 b9) (neg2 b91) (neg2 b29) b371
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b172 : ¬ v 172 := u3x2 (d4104 v h) (neg2 b59) b69
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b95 : ¬ v 95 := u3x1 h.g7.c633 (neg2 b70) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b16 : ¬ v 16 := u7x3 (d7306 v h) (neg2 b86) b20 (neg2 b3) (neg2 b93) b71 b371
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d7595 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x0 (d7512 v h) (neg2 b91) b371
  have b15 : ¬ v 15 := u4x0 (d7579 v h) (neg2 b91) (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b31 : ¬ v 31 := u4x0 (d7592 v h) (neg2 b91) (neg2 b29) b371
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b9 : ¬ v 9 := u4x0 (d7594 v h) (neg2 b91) (neg2 b29) b371
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b247 : v 247 := u6x3 h.g14.c1208 b9 b245 b246 b248 b249
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b84 : ¬ v 84 := u2x1 h.g13.c1200 (neg2 b247)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b122 : ¬ v 122 := u2x0 h.g8.c690 (neg2 b88)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b17 : v 17 := u3x2 h.g7.c631 (neg2 b70) (neg2 b93)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b20 : ¬ v 20 := u9x7 (d7408 v h) b9 (neg2 b16) (neg2 b5) b21 b10 (neg2 b244) (neg2 b173) b371
  exact u7x7 (d7314 v h) (neg2 b247) b114 b20 (neg2 b3) (neg2 b16) (neg2 b138) b371

theorem d7596 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 443 ∨ v 575 ∨ ¬ v 475 ∨ v 19 ∨ ¬ v 24 ∨ v 27 ∨ ¬ v 15 ∨ v 340 ∨ v 292 ∨ ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b381 : ¬ v 381 := u3x1 h.g27.c2423 (neg2 b475) b31
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b444 : v 444 := u12x4 (d5256 v h) b19 b339 b291 (neg2 b86) b340 b292 b289 b337 b443 b336 b288
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d7597 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 24 ∨ ¬ v 8 ∨ ¬ v 30 ∨ v 27 ∨ v 25 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 102 ∨ v 194 ∨ ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 20 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b479 : v 479 := u5x1 h.g28.c2460 b25 b480 b481 b482
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b378 : v 378 := u2x1 h.g28.c2450 (neg2 b479)
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b31 : v 31 := u14x0 (d7596 v h) b443 b575 (neg2 b475) b19 (neg2 b24) b27 (neg2 b15) b340 b292 (neg2 b84) (neg2 b101) (neg2 b93) b371
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b362 : ¬ v 362 := u3x0 h.g22.c1958 (neg2 b86) b23
  have b314 : ¬ v 314 := u3x0 h.g18.c1586 (neg2 b86) b23
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d7598 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 23 ∨ v 5 ∨ ¬ v 30 ∨ v 476 ∨ v 27 ∨ ¬ v 38 ∨ ¬ v 69 ∨ ¬ v 173 ∨ v 20 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b193 : ¬ v 193 := u8x4 (d7255 v h) b5 b179 (neg2 b31) (neg2 b209) (neg2 b173) b177 b371
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b344 : ¬ v 344 := u3x0 h.g20.c1822 (neg2 b86) b20
  have b296 : ¬ v 296 := u3x0 h.g16.c1450 (neg2 b86) b20
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b362 : ¬ v 362 := u3x0 h.g22.c1958 (neg2 b86) b23
  have b314 : ¬ v 314 := u3x0 h.g18.c1586 (neg2 b86) b23
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d7599 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 173 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b16 : ¬ v 16 := u5x3 (d7479 v h) (neg2 b15) (neg2 b69) (neg2 b173) b371
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b5 : ¬ v 5 := u15x0 (d7597 v h) (neg2 b24) (neg2 b8) (neg2 b30) b27 b25 (neg2 b15) (neg2 b38) (neg2 b102) b194 (neg2 b84) (neg2 b101) (neg2 b93) b20 b371
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b31 : ¬ v 31 := u11x0 (d7598 v h) b23 b5 (neg2 b30) b476 b27 (neg2 b38) (neg2 b69) (neg2 b173) b20 b371
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b344 : ¬ v 344 := u3x0 h.g20.c1822 (neg2 b86) b20
  have b296 : ¬ v 296 := u3x0 h.g16.c1450 (neg2 b86) b20
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  exact u14x14 (d7596 v h) b31 b443 b575 (neg2 b475) b19 (neg2 b24) b27 (neg2 b15) b340 b292 (neg2 b84) (neg2 b101) (neg2 b93) b371

theorem d7600 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 173 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b15 : ¬ v 15 := u5x0 (d7599 v h) (neg2 b173) b20 (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b16 : ¬ v 16 := u7x3 (d7306 v h) (neg2 b86) b20 (neg2 b3) (neg2 b93) b71 b371
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d7601 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 173 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b15 : ¬ v 15 := u5x0 (d7599 v h) (neg2 b173) b20 (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b10 : ¬ v 10 := u6x0 (d7600 v h) (neg2 b13) (neg2 b173) b20 (neg2 b29) b371
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b86 : ¬ v 86 := u7x0 (d7306 v h) b20 (neg2 b3) (neg2 b16) (neg2 b93) b71 b371
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b27 : v 27 := u6x0 h.g11.c960 b185 b186 b187 b188 b189
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b475 : v 475 := u11x7 (d6317 v h) b28 (neg2 b94) (neg2 b101) b296 b344 b343 b295 b342 b294 b476
  have b611 : v 611 := u11x8 (d5088 v h) b32 b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b366 b318
  have b382 : ¬ v 382 := u3x1 h.g27.c2424 (neg2 b475) b32
  exact u2x2 h.g38.c3420 (neg2 b611) b382

theorem d7603 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 12 ∨ ¬ v 64 ∨ v 443 ∨ v 27 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 9 ∨ v 88 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b290 : ¬ v 290 := u3x0 h.g16.c1406 (neg2 b87) b27
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b22 : ¬ v 22 := u7x4 (d4937 v h) b88 b21 (neg2 b12) b10 (neg2 b138) b371
  have b444 : v 444 := u9x2 (d7477 v h) b27 b443 b339 b291 (neg2 b101) b338 b290 b371
  exact u3x3 h.g26.c2305 (neg2 b444) (neg2 b64) b22

theorem d7604 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 30 ∨ ¬ v 16 ∨ v 11 ∨ v 27 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 9 ∨ v 328 ∨ v 280 ∨ v 88 ∨ ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 20 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b380 : ¬ v 380 := u3x1 h.g27.c2422 (neg2 b475) b30
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b12 : v 12 := u8x0 (d7321 v h) b358 b310 b539 b540 (neg2 b84) (neg2 b92) b371
  have b87 : ¬ v 87 := u13x0 (d7603 v h) (neg2 b12) (neg2 b64) b443 b27 b26 (neg2 b5) (neg2 b2) (neg2 b9) b88 (neg2 b101) (neg2 b93) b371
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d7605 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 173 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b15 : ¬ v 15 := u5x0 (d7599 v h) (neg2 b173) b20 (neg2 b29) b371
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b13 : ¬ v 13 := u5x0 (d7601 v h) (neg2 b173) b20 (neg2 b29) b371
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b27 : ¬ v 27 := u7x3 (d7316 v h) (neg2 b5) b252 b247 (neg2 b29) b95 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b86 : ¬ v 86 := u7x0 (d7306 v h) b20 (neg2 b3) (neg2 b16) (neg2 b93) b71 b371
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b30 : ¬ v 30 := u4x0 h.g5.c446 (neg2 b31) (neg2 b38) (neg2 b39)
  have b475 : ¬ v 475 := u17x0 (d7604 v h) b30 (neg2 b16) b11 b27 b26 (neg2 b5) (neg2 b2) (neg2 b9) b328 b280 b88 (neg2 b84) (neg2 b101) (neg2 b93) b20 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b87 : ¬ v 87 := u12x0 (d6618 v h) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b380 : v 380 := u11x0 (d7584 v h) b401 b402 (neg2 b84) (neg2 b101) b154 b26 (neg2 b9) (neg2 b5) (neg2 b29) b371
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b539 : ¬ v 539 := u3x0 h.g31.c2676 (neg2 b382) b15
  have b12 : v 12 := u8x0 (d7321 v h) b358 b310 b539 b540 (neg2 b84) (neg2 b92) b371
  have b22 : ¬ v 22 := u4x2 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b24)
  have b575 : ¬ v 575 := u3x0 h.g35.c3054 (neg2 b380) b22
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  exact u9x9 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575 b19

theorem d7606 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b15 : ¬ v 15 := u5x0 (d7599 v h) (neg2 b173) b20 (neg2 b29) b371
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b13 : ¬ v 13 := u5x0 (d7601 v h) (neg2 b173) b20 (neg2 b29) b371
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b5 : v 5 := u6x0 h.g10.c932 b175 b176 b177 b178 b179
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b27 : ¬ v 27 := u7x3 (d7316 v h) (neg2 b5) b252 b247 (neg2 b29) b95 b371
  have b254 : v 254 := u7x2 (d7272 v h) b95 (neg2 b5) b249 b247 b252 b371
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b86 : ¬ v 86 := u7x0 (d7306 v h) b20 (neg2 b3) (neg2 b16) (neg2 b93) b71 b371
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b188 : v 188 := u6x4 h.g11.c960 b27 b185 b186 b187 b189
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b30 : ¬ v 30 := u4x0 h.g5.c446 (neg2 b31) (neg2 b38) (neg2 b39)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b476 : v 476 := u5x0 (d7605 v h) (neg2 b173) b20 (neg2 b29) b371
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g31.c2676 (neg2 b382) b15
  have b12 : v 12 := u8x0 (d7321 v h) b358 b310 b539 b540 (neg2 b84) (neg2 b92) b371
  have b40 : ¬ v 40 := u4x3 h.g3.c251 (neg2 b12) (neg2 b16) (neg2 b38)
  have b443 : v 443 := u8x5 (d4989 v h) (neg2 b102) b35 b40 b612 b508 (neg2 b377) b444
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  have b22 : v 22 := u3x2 h.g26.c2296 (neg2 b443) (neg2 b380)
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d7607 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 93 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b290 : ¬ v 290 := u3x0 h.g16.c1405 (neg2 b86) b19
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b16 : ¬ v 16 := u7x3 (d7306 v h) (neg2 b86) b20 (neg2 b3) (neg2 b93) b71 b371
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b24 : v 24 := u10x0 (d6612 v h) b256 b221 b257 (neg2 b69) (neg2 b73) (neg2 b29) b20 (neg2 b17) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b95 : v 95 := u7x0 (d7272 v h) (neg2 b5) b254 b249 b247 b252 b371
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x1 (d4881 v h) (neg2 b172) (neg2 b69) (neg2 b59)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b443 : ¬ v 443 := u4x3 h.g40.c3599 (neg2 b69) (neg2 b172) (neg2 b373)
  have b444 : v 444 := u12x6 (d5828 v h) b35 (neg2 b95) b338 b290 b289 b337 b292 b340 b336 b288 b443
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b335 : ¬ v 335 := u7x3 (d4217 v h) b19 (neg2 b86) b336 b340 b337 (neg2 b93)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b8 : ¬ v 8 := u6x2 (d6078 v h) (neg2 b18) (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b65 : ¬ v 65 := u10x5 (d4301 v h) (neg2 b378) b414 b413 b445 b446 b8 b20 (neg2 b3) (neg2 b17)
  have b380 : v 380 := u11x0 (d7584 v h) b401 b402 (neg2 b84) (neg2 b101) b154 b26 (neg2 b9) (neg2 b5) (neg2 b29) b371
  have b507 : v 507 := u12x9 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b348 b300
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b475 : v 475 := u5x2 (d7081 v h) (neg2 b507) b476 (neg2 b209) (neg2 b244)
  have b39 : v 39 := u3x2 h.g29.c2549 (neg2 b507) (neg2 b381)
  have b31 : v 31 := u3x2 h.g27.c2423 (neg2 b475) (neg2 b381)
  exact u5x5 (d7577 v h) (neg2 b380) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)

theorem d7608 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b290 : ¬ v 290 := u3x0 h.g16.c1405 (neg2 b86) b19
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x1 (d4881 v h) (neg2 b172) (neg2 b69) (neg2 b59)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b16 : ¬ v 16 := u7x3 (d7306 v h) (neg2 b86) b20 (neg2 b3) (neg2 b93) b71 b371
  have b24 : v 24 := u10x0 (d6612 v h) b256 b221 b257 (neg2 b69) (neg2 b73) (neg2 b29) b20 (neg2 b17) (neg2 b93)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b95 : v 95 := u7x0 (d7272 v h) (neg2 b5) b254 b249 b247 b252 b371
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b443 : ¬ v 443 := u4x3 h.g40.c3599 (neg2 b69) (neg2 b172) (neg2 b373)
  have b444 : v 444 := u12x6 (d5828 v h) b35 (neg2 b95) b338 b290 b289 b337 b292 b340 b336 b288 b443
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b9 : ¬ v 9 := u5x0 (d7607 v h) (neg2 b93) b20 (neg2 b29) b371
  have b248 : v 248 := u6x4 h.g14.c1208 b9 b245 b246 b247 b249
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u11x11 (d6889 v h) (neg2 b61) (neg2 b18) (neg2 b6) b7 b20 (neg2 b36) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d7609 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 9 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b16 : ¬ v 16 := u10x4 (d7533 v h) b173 b222 (neg2 b3) (neg2 b29) (neg2 b2) b212 b7 (neg2 b5) b371
  have b27 : v 27 := u10x5 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 (neg2 b36) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b224 : v 224 := u11x6 (d7567 v h) b252 b10 (neg2 b17) b222 b247 b9 b254 (neg2 b5) (neg2 b29) b371
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d7610 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 9 ∨ ¬ v 2 ∨ v 247 ∨ v 222 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 5 ∨ v 20 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d7611 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b8 : ¬ v 8 := u5x0 (d7609 v h) b9 b20 (neg2 b29) b371
  have b14 : ¬ v 14 := u10x0 (d7610 v h) b9 (neg2 b2) b247 b222 (neg2 b17) (neg2 b18) (neg2 b5) b20 b371
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b248 : v 248 := u6x4 h.g14.c1208 b9 b245 b246 b247 b249
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d7612 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b9 : v 9 := u4x0 (d7611 v h) b20 (neg2 b29) b371
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b95 : v 95 := u10x2 (d6434 v h) b88 b251 b21 b255 b250 (neg2 b17) b256 b10 (neg2 b3)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b8 : ¬ v 8 := u6x2 (d6078 v h) (neg2 b18) (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b411 : ¬ v 411 := u4x0 (d6998 v h) (neg2 b69) (neg2 b137) b372
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b1 : ¬ v 1 := u4x1 (d4881 v h) (neg2 b172) (neg2 b69) (neg2 b59)
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b296 : ¬ v 296 := u3x0 h.g16.c1450 (neg2 b86) b20
  have b344 : ¬ v 344 := u3x0 h.g20.c1822 (neg2 b86) b20
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b7 : v 7 := u10x7 (d7533 v h) b173 b222 (neg2 b3) (neg2 b29) (neg2 b16) (neg2 b2) b212 (neg2 b5) b371
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b412 : v 412 := u12x8 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b411 b330 b282
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b65 : ¬ v 65 := u3x1 h.g24.c2180 (neg2 b412) b14
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b507 : v 507 := u12x10 (d6903 v h) (neg2 b95) b508 b304 b352 b21 b349 b301 (neg2 b86) b348 b300 b37
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b475 : v 475 := u12x11 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344
  have b380 : v 380 := u11x0 (d7584 v h) b401 b402 (neg2 b84) (neg2 b101) b154 b26 (neg2 b9) (neg2 b5) (neg2 b29) b371
  have b39 : v 39 := u3x2 h.g29.c2549 (neg2 b507) (neg2 b381)
  have b31 : v 31 := u3x2 h.g27.c2423 (neg2 b475) (neg2 b381)
  exact u5x5 (d7577 v h) (neg2 b380) (neg2 b475) (neg2 b507) (neg2 b31) (neg2 b39)

theorem d7613 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b173 : ¬ v 173 := u4x0 (d7606 v h) b20 (neg2 b29) b371
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b344 : ¬ v 344 := u3x0 h.g20.c1822 (neg2 b86) b20
  have b296 : ¬ v 296 := u3x0 h.g16.c1450 (neg2 b86) b20
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b411 : ¬ v 411 := u4x0 (d6998 v h) (neg2 b69) (neg2 b137) b372
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b93 : ¬ v 93 := u4x0 (d7608 v h) b20 (neg2 b29) b371
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b9 : v 9 := u4x0 (d7611 v h) b20 (neg2 b29) b371
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b8 : ¬ v 8 := u6x2 (d6078 v h) (neg2 b18) (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b223 : ¬ v 223 := u4x0 (d7612 v h) b20 (neg2 b29) b371
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b100 : ¬ v 100 := u2x1 h.g12.c1096 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b7 : v 7 := u12x2 (d6944 v h) (neg2 b24) b8 (neg2 b3) b217 b212 (neg2 b2) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b371
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b607 : ¬ v 607 := u7x0 (d7308 v h) b26 (neg2 b2) (neg2 b5) b28 b27 b20
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b412 : v 412 := u12x8 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b411 b330 b282
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b62 : ¬ v 62 := u3x1 h.g24.c2177 (neg2 b412) b8
  have b66 : ¬ v 66 := u3x1 h.g24.c2181 (neg2 b412) b16
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b504 : ¬ v 504 := u2x0 h.g29.c2518 b62
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b40 : v 40 := u13x3 (d6585 v h) (neg2 b85) b367 b319 b16 (neg2 b101) b607 b251 b250 b608 b366 b318 b10
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b32 : v 32 := u5x0 h.g29.c2526 b503 b504 b505 b506
  exact u4x4 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38) (neg2 b40)

theorem d7614 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b27 : ¬ v 27 := u7x3 (d7316 v h) (neg2 b5) b252 b247 (neg2 b29) b95 b371
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b32 : v 32 := u6x3 (d7441 v h) b10 (neg2 b244) (neg2 b20) (neg2 b29) b371
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b21 : ¬ v 21 := u7x1 (d7130 v h) b15 b248 b213 (neg2 b20) (neg2 b84) b371
  have b143 : v 143 := u8x1 (d7409 v h) (neg2 b122) b213 b214 b99 b148 (neg2 b20) b371
  have b17 : ¬ v 17 := u10x6 (d6434 v h) b88 b251 b95 b21 b255 b250 b256 b10 (neg2 b3)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  exact u8x8 (d7399 v h) b17 (neg2 b13) b213 b214 (neg2 b5) b194 (neg2 b173) b371

theorem d7615 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr z))
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b254 : v 254 := u7x2 (d7263 v h) (neg2 b173) (neg2 b29) b209 b252 b35 b371
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u7x7 (d7458 v h) b209 (neg2 b244) b10 (neg2 b29) (neg2 b173) (neg2 b16) b371

theorem d7616 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 9 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u4x0 (d7614 v h) (neg2 b9) (neg2 b29) b371
  have b209 : v 209 := u3x0 (d7615 v h) (neg2 b29) b371
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b32 : v 32 := u6x3 (d7441 v h) b10 (neg2 b244) (neg2 b20) (neg2 b29) b371
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b21 : ¬ v 21 := u9x1 (d7482 v h) b10 (neg2 b20) b123 (neg2 b244) (neg2 b69) (neg2 b173) (neg2 b16) b371
  have b25 : ¬ v 25 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b32)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b17 : ¬ v 17 := u10x6 (d6434 v h) b88 b251 b95 b21 b255 b250 b256 b10 (neg2 b3)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b98 : v 98 := u10x2 (d6577 v h) b58 b123 (neg2 b20) b17 b120 b110 b33 (neg2 b36) b113
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  exact u12x12 (d7480 v h) (neg2 b98) b187 b192 (neg2 b30) (neg2 b38) (neg2 b13) b5 (neg2 b209) b189 (neg2 b29) b177 b371

theorem d7617 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 9 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b209 : v 209 := u3x0 (d7615 v h) (neg2 b29) b371
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b10 : v 10 := u4x0 (d7616 v h) (neg2 b9) (neg2 b29) b371
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b5 : ¬ v 5 := u4x0 (d7614 v h) (neg2 b9) (neg2 b29) b371
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b15 : ¬ v 15 := u5x0 (d7479 v h) (neg2 b69) (neg2 b173) (neg2 b16) b371
  have b17 : ¬ v 17 := u7x0 (d7445 v h) (neg2 b3) (neg2 b10) b257 b258 (neg2 b16) b371
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b98 : v 98 := u10x2 (d6577 v h) b58 b123 (neg2 b20) b17 b120 b110 b33 (neg2 b36) b113
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u12x12 (d7480 v h) (neg2 b98) b187 b192 (neg2 b30) (neg2 b38) (neg2 b13) b5 (neg2 b209) b189 (neg2 b29) b177 b371

theorem d7618 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr z))
  have b209 : v 209 := u3x0 (d7615 v h) (neg2 b29) b371
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b10 : v 10 := u4x0 (d7616 v h) (neg2 b9) (neg2 b29) b371
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b16 : ¬ v 16 := u4x0 (d7617 v h) (neg2 b9) (neg2 b29) b371
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  exact u10x10 (d6577 v h) b58 b123 b98 (neg2 b20) b17 b120 b110 b33 (neg2 b36) b113

theorem d7619 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr z)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b91 : ¬ v 91 := u3x0 (d7595 v h) (neg2 b29) b371
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b20 : v 20 := u3x0 (d7613 v h) (neg2 b29) b371
  have b173 : v 173 := u4x0 (d6945 v h) (neg2 b20) (neg2 b29) b371
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b9 : ¬ v 9 := u3x0 (d7618 v h) (neg2 b29) b371
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b17 : v 17 := u10x4 (d6577 v h) b58 b123 b98 (neg2 b20) b120 b110 b33 (neg2 b36) b113
  have b16 : ¬ v 16 := u5x3 (d7479 v h) (neg2 b15) (neg2 b69) (neg2 b173) b371
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d7620 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 98 ∨ ¬ v 173 ∨ ¬ v 10 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b29 : ¬ v 29 := u2x0 (d7619 v h) b371
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b88 : ¬ v 88 := u6x1 (d4916 v h) b33 b124 b371 (neg2 b59) (neg2 b208)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b395 : ¬ v 395 := u2x0 h.g23.c2105 b371
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  have b91 : ¬ v 91 := u3x1 (d7512 v h) b5 b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b17 : v 17 := u10x4 (d6577 v h) b58 b123 b98 (neg2 b20) b120 b110 b33 (neg2 b36) b113
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b92 : ¬ v 92 := u9x0 (d6964 v h) (neg2 b30) (neg2 b32) (neg2 b17) (neg2 b20) (neg2 b208) (neg2 b27) (neg2 b173) b371
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b7 : ¬ v 7 := u4x0 h.g0.c50 (neg2 b15) (neg2 b20) (neg2 b24)
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b149 : v 149 := u6x5 h.g9.c808 b18 b145 b146 b147 b148
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b396 : v 396 := u5x2 h.g24.c2115 b9 b395 b397 b398
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b63 : ¬ v 63 := u2x1 h.g23.c2108 (neg2 b396)
  have b475 : v 475 := u12x11 (d5231 v h) b28 b343 b295 b298 b346 b476 b342 b294 (neg2 b94) b296 b344
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u3x3 h.g27.c2421 (neg2 b475) (neg2 b379) b29

theorem d7621 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ ¬ v 173 ∨ ¬ v 10 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b29 : ¬ v 29 := u2x0 (d7619 v h) b371
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b87 : ¬ v 87 := u4x1 (d7365 v h) b25 (neg2 b208) (neg2 b59)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b9 : v 9 := u5x0 (d7620 v h) b98 (neg2 b173) (neg2 b10) b371
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b91 : ¬ v 91 := u3x1 (d7512 v h) b5 b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : v 17 := u10x4 (d6577 v h) b58 b123 b98 (neg2 b20) b120 b110 b33 (neg2 b36) b113
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d7622 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 10 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr z))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b29 : ¬ v 29 := u2x0 (d7619 v h) b371
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b88 : ¬ v 88 := u6x1 (d4916 v h) b33 b124 b371 (neg2 b59) (neg2 b208)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b36 : v 36 := u2x0 (d7385 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b387 : ¬ v 387 := u2x0 h.g23.c2083 b371
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b16 : ¬ v 16 := u5x3 (d7444 v h) b29 b262 (neg2 b173) b371
  have b27 : v 27 := u3x1 (d5226 v h) (neg2 b173) b209
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b87 : ¬ v 87 := u4x1 (d7365 v h) b25 (neg2 b208) (neg2 b59)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b98 : v 98 := u4x0 (d7621 v h) (neg2 b173) (neg2 b10) b371
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b249 : ¬ v 249 := u2x0 h.g13.c1206 (neg2 b98)
  have b9 : v 9 := u3x2 h.g13.c1189 (neg2 b244) (neg2 b98)
  have b5 : ¬ v 5 := u7x1 (d7272 v h) b95 b254 b249 b247 b252 b371
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b91 : ¬ v 91 := u3x1 (d7512 v h) b5 b371
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b388 : v 388 := u5x2 h.g23.c2093 b5 b387 b389 b390
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b61 : ¬ v 61 := u2x1 h.g23.c2086 (neg2 b388)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b475 : v 475 := u12x6 (d5850 v h) (neg2 b98) b295 b343 b28 b344 b296 (neg2 b94) b342 b294 b476 b7
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b446 : ¬ v 446 := u4x2 h.g41.c3850 (neg2 b173) (neg2 b208) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3849 (neg2 b173) (neg2 b208) (neg2 b475)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d7623 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr z)
  have b29 : ¬ v 29 := u2x0 (d7619 v h) b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b3 : v 3 := u2x0 (d7565 v h) b371
  have b6 : v 6 := u2x0 (d7229 v h) b371
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b5 : v 5 := u4x3 (d4752 v h) (neg2 b172) b68 b67
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b7 : ¬ v 7 := u12x0 (d6973 v h) (neg2 b3) b217 (neg2 b2) b222 (neg2 b17) (neg2 b5) (neg2 b6) b219 b224 (neg2 b18) b371
  have b20 : v 20 := u11x7 (d6283 v h) b101 b220 b210 b221 b211 b212 b222 (neg2 b18) b7 (neg2 b2)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d7624 (v : Nat → Prop) (h : Inputs v) : v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : ¬ v 371 := fun z => rejected z
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b240 : ¬ v 240 := u2x0 h.g13.c1152 (neg2 b59)
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b33 : ¬ v 33 := u2x0 (d7358 v h) b371
  have b207 : ¬ v 207 := u2x0 (d7368 v h) b371
  have b35 : ¬ v 35 := u2x0 (d7549 v h) b371
  have b29 : ¬ v 29 := u2x0 (d7619 v h) b371
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b88 : ¬ v 88 := u6x1 (d4916 v h) b33 b124 b371 (neg2 b59) (neg2 b208)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b172 : ¬ v 172 := u2x0 (d7623 v h) b371
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b16 : ¬ v 16 := u5x3 (d7444 v h) b29 b262 (neg2 b173) b371
  have b10 : ¬ v 10 := u3x1 (d7622 v h) (neg2 b173) b371
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 h.g14.c1222 b10 b250 b251 b252 b253 b254

theorem d7625 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 := by
  apply Classical.byContradiction
  intro rejected
  have b415 : v 415 := Classical.byContradiction (fun z => rejected z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u2x2 h.g25.c2199 (neg2 b415) (neg2 b371)

theorem d7626 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 := by
  apply Classical.byContradiction
  intro rejected
  have b447 : v 447 := Classical.byContradiction (fun z => rejected z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u2x2 h.g26.c2325 (neg2 b447) (neg2 b371)

theorem d7627 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 := by
  apply Classical.byContradiction
  intro rejected
  have b479 : v 479 := Classical.byContradiction (fun z => rejected z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u2x2 h.g28.c2451 (neg2 b479) (neg2 b371)

theorem d7628 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 := by
  apply Classical.byContradiction
  intro rejected
  have b511 : v 511 := Classical.byContradiction (fun z => rejected z)
  have b371 : v 371 := u1x0 (d7624 v h) 
  exact u2x2 h.g29.c2577 (neg2 b511) (neg2 b371)

theorem d7629 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 484 ∨ v 483 ∨ v 480 ∨ ¬ v 18 ∨ v 26 ∨ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inl z))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b480 : ¬ v 480 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b482 : v 482 := u5x4 h.g28.c2460 b25 b479 b480 b481
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d7637 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 476 ∨ v 540 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b478 : ¬ v 478 := u3x0 h.g28.c2443 (neg2 b323) b25
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : ¬ v 293 := u3x1 h.g31.c2690 (neg2 b541) b7
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d7638 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 580 ∨ v 540 ∨ ¬ v 84 ∨ v 25 ∨ v 13 ∨ ¬ v 94 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b579 : ¬ v 579 := u3x0 h.g35.c3090 (neg2 b371) b25
  have b581 : ¬ v 581 := u3x0 h.g35.c3107 (neg2 b275) b25
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : ¬ v 359 := u3x1 h.g31.c2700 (neg2 b542) b13
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d7643 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 476 ∨ v 580 ∨ v 25 ∨ v 31 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b579 : ¬ v 579 := u3x0 h.g35.c3090 (neg2 b371) b25
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b478 : ¬ v 478 := u3x0 h.g28.c2443 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d7645 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 476 ∨ v 406 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 31 ∨ v 13 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b403 : v 403 := u5x1 h.g24.c2137 b13 b404 b405 b406
  exact u2x2 h.g24.c2128 (neg2 b403) (neg2 b381)

theorem d7646 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 406 ∨ v 580 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 31 ∨ v 13 ∨ ¬ v 94 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b579 : ¬ v 579 := u3x0 h.g35.c3090 (neg2 b371) b25
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b359 : ¬ v 359 := u9x0 (d7645 v h) b476 b406 b7 (neg2 b84) b25 b31 b13 b1
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b541 : ¬ v 541 := u3x0 h.g31.c2692 (neg2 b311) b13
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b403 : v 403 := u5x1 h.g24.c2137 b13 b404 b405 b406
  exact u2x2 h.g24.c2128 (neg2 b403) (neg2 b381)

theorem d7647 (v : Nat → Prop) (h : Inputs v) : v 406 ∨ v 580 ∨ v 1 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 31 ∨ v 13 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b406 : ¬ v 406 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u10x0 (d7646 v h) b406 b580 b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b275 : ¬ v 275 := u8x0 (d7638 v h) b580 b540 (neg2 b84) b25 b13 (neg2 b94) b1
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  exact u5x5 h.g24.c2137 b13 b403 b404 b405 b406

theorem d7648 (v : Nat → Prop) (h : Inputs v) : v 580 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 31 ∨ v 13 ∨ ¬ v 94 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : ¬ v 580 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b579 : ¬ v 579 := u3x0 h.g35.c3090 (neg2 b371) b25
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b406 : v 406 := u9x0 (d7647 v h) b580 b1 b7 (neg2 b84) b25 b31 b13 (neg2 b94)
  have b323 : v 323 := u2x1 h.g24.c2134 (neg2 b406)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b476 : v 476 := u6x1 (d7643 v h) (neg2 b323) b580 b25 b31 (neg2 b94)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2692 (neg2 b311) b13
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d7649 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 540 ∨ v 476 ∨ v 7 ∨ ¬ v 84 ∨ v 25 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b341 : ¬ v 341 := u3x1 h.g31.c2698 (neg2 b542) b7
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u2x2 h.g28.c2442 (neg2 b478) b341

theorem d7664 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 412 ∨ v 411 ∨ v 580 ∨ v 28 ∨ v 26 ∨ v 579 ∨ ¬ v 94 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u3x3 h.g35.c3116 (neg2 b582) (neg2 b329) b26

theorem d7682 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 1 ∨ v 373 ∨ v 25 ∨ v 372 ∨ v 7 ∨ v 476 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b323 : ¬ v 323 := u7x0 (d7637 v h) b476 b540 b7 (neg2 b84) b25 b1
  have b275 : ¬ v 275 := u7x0 (d7649 v h) b540 b476 b7 (neg2 b84) b25 b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d7688 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 3 ∨ v 118 ∨ v 108 ∨ v 58 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 65 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b107 : v 107 := u6x3 h.g7.c656 b3 b105 b106 b108 b109
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d7701 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 209 ∨ v 7 ∨ v 205 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d7702 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 28 ∨ v 373 ∨ v 13 ∨ ¬ v 80 ∨ v 7 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d7703 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 373 ∨ v 13 ∨ ¬ v 80 ∨ v 7 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b341 : ¬ v 341 := u7x0 (d7702 v h) b28 b373 b13 (neg2 b80) b7 (neg2 b94)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d7718 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 414 ∨ ¬ v 375 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d7719 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 341 ∨ v 486 ∨ v 482 ∨ v 25 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 487 ∨ v 483 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b27 : v 27 := u9x7 (d6151 v h) b341 b487 b479 b25 b480 b488 (neg2 b6) (neg2 b3)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  exact u2x2 h.g28.c2467 (neg2 b485) b42

theorem d7721 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 341 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b17 : ¬ v 17 := u13x10 (d7719 v h) b62 b341 b486 b482 b25 (neg2 b2) (neg2 b5) (neg2 b3) b487 b483 (neg2 b18) (neg2 b6)
  have b27 : v 27 := u9x7 (d6151 v h) b341 b487 b479 b25 b480 b488 (neg2 b6) (neg2 b3)
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  exact u4x4 (d5136 v h) (neg2 b136) b26 b25 b68

theorem d7723 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 17 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 293 ∨ v 392 ∨ v 412 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b23 : v 23 := u3x2 h.g26.c2322 (neg2 b446) (neg2 b359)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d7725 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 2 ∨ ¬ v 293 ∨ v 135 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d7726 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 62 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 293 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b341 : ¬ v 341 := u5x0 (d7725 v h) (neg2 b2) (neg2 b293) b135 (neg2 b171)
  exact u10x10 (d7721 v h) b62 b341 b25 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b79)

theorem d7727 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 41 ∨ v 498 ∨ ¬ v 27 ∨ v 496 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 495 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b496 : ¬ v 496 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b495 : ¬ v 495 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b497 : v 497 := u5x3 h.g28.c2504 b30 b495 b496 b498
  exact u2x2 h.g28.c2500 (neg2 b497) b46

theorem d7728 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 414 ∨ ¬ v 375 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7729 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 62 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 293 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b479 : ¬ v 479 := u1x0 (d7627 v h) 
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b135 : v 135 := u10x0 (d7726 v h) b62 (neg2 b2) (neg2 b18) b25 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b293) (neg2 b171)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b496 : ¬ v 496 := u2x0 h.g28.c2496 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b17 : ¬ v 17 := u13x10 (d7719 v h) b62 b341 b486 b482 b25 (neg2 b2) (neg2 b5) (neg2 b3) b487 b483 (neg2 b18) (neg2 b6)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b446 : ¬ v 446 := u3x0 h.g26.c2317 (neg2 b323) b17
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b12 : ¬ v 12 := u8x0 (d7727 v h) (neg2 b41) b498 (neg2 b27) b496 (neg2 b3) (neg2 b6) b495
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b298 : v 298 := u6x5 h.g16.c1423 (neg2 b293) b294 b295 b296 b297
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  have b365 : v 365 := u2x1 h.g39.c3494 (neg2 b618)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d7730 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 293 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b135 : v 135 := u10x0 (d7726 v h) b62 (neg2 b2) (neg2 b18) b25 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b293) (neg2 b171)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b341 : v 341 := u10x0 (d7729 v h) b62 (neg2 b2) (neg2 b18) b25 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b293) (neg2 b171)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d7741 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 323 ∨ ¬ v 6 ∨ ¬ v 335 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b562 : v 562 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u3x2 h.g33.c2901 (neg2 b562) (neg2 b323)
  have b43 : v 43 := u3x2 h.g33.c2903 (neg2 b562) (neg2 b335)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d7747 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 311 ∨ ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  exact u3x3 h.g23.c2062 (neg2 b374) (neg2 b311) b13

theorem d7748 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 311 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b26 : v 26 := u3x2 h.g28.c2444 (neg2 b478) (neg2 b329)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b23 : v 23 := u5x0 h.g27.c2389 b467 b468 b469 b470
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d7752 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 469 ∨ ¬ v 31 ∨ v 441 ∨ ¬ v 32 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b23 : ¬ v 23 := u4x0 h.g4.c336 (neg2 b24) (neg2 b31) (neg2 b32)
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b470 : v 470 := u5x4 h.g27.c2389 b23 b467 b468 b469
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  have b55 : v 55 := u2x1 h.g27.c2388 (neg2 b470)
  exact u4x4 h.g6.c504 (neg2 b31) (neg2 b32) (neg2 b55) (neg2 b56)

theorem d7753 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 32 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u4x3 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44)
  have b473 : ¬ v 473 := u2x0 h.g27.c2396 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b24 : ¬ v 24 := u7x0 (d7752 v h) b469 (neg2 b31) b441 (neg2 b32) (neg2 b62) (neg2 b171)
  have b474 : v 474 := u5x4 h.g27.c2400 b24 b471 b472 b473
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  have b55 : ¬ v 55 := u4x2 h.g6.c504 (neg2 b31) (neg2 b32) (neg2 b56)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7755 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 7 ∨ v 94 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d7762 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 209 ∨ v 357 ∨ v 362 ∨ v 364 ∨ v 358 ∨ v 553 ∨ v 581 ∨ v 552 ∨ v 580 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d7763 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : v 51 := u3x2 h.g10.c897 (neg2 b171) (neg2 b83)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d7764 (v : Nat → Prop) (h : Inputs v) : ¬ v 593 ∨ ¬ v 353 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b593 : v 593 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b466 : ¬ v 466 := u2x0 h.g27.c2376 (neg2 b353)
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b287 : ¬ v 287 := u3x1 h.g37.c3233 (neg2 b593) b51
  have b281 : ¬ v 281 := u3x1 h.g37.c3232 (neg2 b593) b50
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d7765 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 353 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2321 (neg2 b446) (neg2 b353) b22

theorem d7766 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 20 ∨ ¬ v 592 ∨ ¬ v 554 ∨ v 223 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 408 ∨ v 400 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 373 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b592 : v 592 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b375 : ¬ v 375 := u3x0 h.g23.c2069 (neg2 b353) b11
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b49)
  have b317 : ¬ v 317 := u3x1 h.g23.c2063 (neg2 b374) b15
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b66 : ¬ v 66 := u3x1 h.g37.c3229 (neg2 b592) b56
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b32 : v 32 := u3x2 h.g32.c2824 (neg2 b554) (neg2 b365)
  exact u4x4 h.g5.c475 (neg2 b30) (neg2 b32) (neg2 b46) (neg2 b48)

theorem d7767 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ ¬ v 554 ∨ v 223 ∨ v 218 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b592 : v 592 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b52 : v 52 := u3x2 h.g36.c3226 (neg2 b592) (neg2 b62)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b12 : ¬ v 12 := u17x0 (d7766 v h) b20 (neg2 b592) (neg2 b554) b223 (neg2 b49) (neg2 b3) b408 b400 (neg2 b2) (neg2 b5) b373 b220 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b79)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b433 : v 433 := u5x3 h.g25.c2252 b12 b431 b432 b434
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b317 : ¬ v 317 := u3x1 h.g23.c2063 (neg2 b374) b15
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b66 : ¬ v 66 := u3x1 h.g37.c3229 (neg2 b592) b56
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b32 : v 32 := u3x2 h.g32.c2824 (neg2 b554) (neg2 b365)
  exact u4x4 h.g5.c475 (neg2 b30) (neg2 b32) (neg2 b46) (neg2 b48)

theorem d7768 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 8 ∨ v 504 ∨ ¬ v 358 ∨ ¬ v 353 ∨ v 218 ∨ ¬ v 49 ∨ v 432 ∨ ¬ v 3 ∨ v 412 ∨ v 216 ∨ v 408 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b504 : ¬ v 504 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b433 : v 433 := u5x3 h.g25.c2252 b12 b431 b432 b434
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b30 : v 30 := u3x2 h.g21.c1928 (neg2 b358) (neg2 b101)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b32 : v 32 := u5x0 h.g29.c2526 b503 b504 b505 b506
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b48 : ¬ v 48 := u4x3 h.g5.c475 (neg2 b30) (neg2 b32) (neg2 b46)
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d7769 (v : Nat → Prop) (h : Inputs v) : v 362 ∨ v 364 ∨ v 209 ∨ v 552 ∨ v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b362 : ¬ v 362 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b593 : ¬ v 593 := u5x0 (d7764 v h) (neg2 b353) (neg2 b49) (neg2 b62) (neg2 b171)
  have b281 : v 281 := u4x0 (d7765 v h) (neg2 b353) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b592 : ¬ v 592 := u13x0 (d7767 v h) (neg2 b554) b223 b218 (neg2 b49) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b68) (neg2 b17) (neg2 b62) (neg2 b79)
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b358 : v 358 := u12x5 (d7762 v h) b83 b209 b357 b362 b364 b553 b581 b552 b580 (neg2 b62) (neg2 b171)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b620 : v 620 := u4x3 (d4247 v h) (neg2 b104) b621 b619
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b52 : v 52 := u3x2 h.g39.c3523 (neg2 b620) (neg2 b62)
  have b504 : ¬ v 504 := u2x0 h.g29.c2519 (neg2 b66)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b12 : v 12 := u16x0 (d7768 v h) b8 b504 (neg2 b358) (neg2 b353) b218 (neg2 b49) b432 (neg2 b3) b412 b216 b408 (neg2 b5) (neg2 b6) b215 (neg2 b79)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b446 : ¬ v 446 := u3x0 h.g26.c2321 (neg2 b353) b22
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b30 : v 30 := u3x2 h.g21.c1928 (neg2 b358) (neg2 b101)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b49)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b32 : v 32 := u5x0 h.g29.c2526 b503 b504 b505 b506
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b48 : ¬ v 48 := u4x3 h.g5.c475 (neg2 b30) (neg2 b32) (neg2 b46)
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d7770 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 64 ∨ v 621 ∨ v 593 ∨ ¬ v 353 ∨ v 355 ∨ v 354 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b621 : ¬ v 621 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b592 : ¬ v 592 := u3x0 h.g36.c3228 (neg2 b64) b54
  have b620 : ¬ v 620 := u3x0 h.g39.c3525 (neg2 b64) b54
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  exact u5x5 (d4239 v h) b358 (neg2 b353) b357 b354 b355

theorem d7771 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 90 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b466 : ¬ v 466 := u2x0 h.g27.c2376 (neg2 b353)
  have b593 : ¬ v 593 := u5x0 (d7764 v h) (neg2 b353) (neg2 b49) (neg2 b62) (neg2 b171)
  have b281 : v 281 := u4x0 (d7765 v h) (neg2 b353) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b564 : v 564 := u4x3 (d4243 v h) b565 (neg2 b90) b563
  have b64 : v 64 := u2x1 h.g33.c2924 (neg2 b564)
  have b52 : v 52 := u3x2 h.g33.c2929 (neg2 b564) (neg2 b62)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b54 : v 54 := u8x0 (d7770 v h) (neg2 b64) b621 b593 (neg2 b353) b355 b354 (neg2 b79)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b465 : v 465 := u5x3 h.g27.c2378 b22 b463 b464 b466
  have b46 : v 46 := u2x1 h.g27.c2374 (neg2 b465)
  have b44 : ¬ v 44 := u4x0 h.g6.c580 (neg2 b46) (neg2 b52) (neg2 b54)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b26 : v 26 := u3x2 h.g32.c2819 (neg2 b554) (neg2 b329)
  have b27 : v 27 := u3x2 h.g32.c2820 (neg2 b554) (neg2 b335)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7773 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 8 ∨ v 20 ∨ ¬ v 582 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b26 : v 26 := u3x2 h.g35.c3116 (neg2 b582) (neg2 b329)
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7774 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 52 ∨ ¬ v 582 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b44 : v 44 := u6x0 (d7773 v h) b8 b20 (neg2 b582) (neg2 b62) (neg2 b171)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b335 : v 335 := u2x1 h.g27.c2375 (neg2 b466)
  have b26 : v 26 := u3x2 h.g35.c3116 (neg2 b582) (neg2 b329)
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7775 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 54 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7776 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 22 ∨ v 498 ∨ v 496 ∨ ¬ v 582 ∨ ¬ v 3 ∨ v 412 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 392 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b496 : ¬ v 496 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b293 : ¬ v 293 := u12x6 (d7723 v h) (neg2 b582) (neg2 b17) b25 (neg2 b3) (neg2 b2) (neg2 b5) b392 b412 (neg2 b18) (neg2 b6) (neg2 b79)
  have b497 : v 497 := u5x3 h.g28.c2504 b30 b495 b496 b498
  exact u2x2 h.g28.c2498 (neg2 b497) b293

theorem d7777 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 8 ∨ v 20 ∨ v 87 ∨ ¬ v 3 ∨ v 216 ∨ v 220 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d7778 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 101 ∨ ¬ v 281 ∨ ¬ v 94 ∨ v 284 ∨ v 283 ∨ v 282 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  exact u6x6 h.g15.c1333 (neg2 b281) b282 b283 b284 b285 b286

theorem d7779 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 582 ∨ ¬ v 94 ∨ v 87 ∨ ¬ v 90 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b284 : ¬ v 284 := u3x0 h.g15.c1363 (neg2 b90) b50
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b290 : ¬ v 290 := u3x0 h.g16.c1408 (neg2 b90) b51
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b564 : v 564 := u4x3 (d4243 v h) b565 (neg2 b90) b563
  have b64 : v 64 := u2x1 h.g33.c2924 (neg2 b564)
  have b52 : v 52 := u3x2 h.g33.c2929 (neg2 b564) (neg2 b62)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d7774 v h) (neg2 b52) (neg2 b582) (neg2 b49) (neg2 b62) (neg2 b171)
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b26 : v 26 := u7x0 (d7778 v h) (neg2 b101) (neg2 b281) (neg2 b94) b284 b283 b282
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b22 : ¬ v 22 := u14x1 (d7776 v h) (neg2 b26) b498 b496 (neg2 b582) (neg2 b3) b412 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) b392 (neg2 b79)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b465 : v 465 := u5x3 h.g27.c2378 b22 b463 b464 b466
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  exact u2x2 h.g27.c2372 (neg2 b465) b287

theorem d7780 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 209 ∨ v 552 ∨ v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b554 : ¬ v 554 := u5x0 (d7771 v h) (neg2 b90) (neg2 b49) (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b281 : ¬ v 281 := u8x0 (d7779 v h) (neg2 b582) (neg2 b94) b87 (neg2 b90) (neg2 b49) (neg2 b62) (neg2 b171)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2322 (neg2 b446) (neg2 b359) b23

theorem d7781 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 359 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2322 (neg2 b446) (neg2 b359) b23

theorem d7782 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 560 ∨ ¬ v 31 ∨ ¬ v 46 ∨ ¬ v 582 ∨ ¬ v 94 ∨ v 292 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b31)
  have b469 : v 469 := u5x3 h.g27.c2389 b23 b467 b468 b470
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b287 : v 287 := u2x1 h.g27.c2383 (neg2 b469)
  have b47 : v 47 := u2x1 h.g27.c2385 (neg2 b469)
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  have b30 : ¬ v 30 := u4x0 h.g5.c474 (neg2 b31) (neg2 b46) (neg2 b47)
  have b89 : v 89 := u2x1 h.g16.c1402 (neg2 b290)
  have b353 : ¬ v 353 := u3x1 h.g35.c3120 (neg2 b582) b30
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u2x2 h.g33.c2900 (neg2 b562) b353

theorem d7783 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 364 ∨ v 209 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b292 : ¬ v 292 := u3x0 h.g16.c1422 (neg2 b104) b51
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b620 : v 620 := u4x3 (d4247 v h) (neg2 b104) b621 b619
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b52 : v 52 := u3x2 h.g39.c3523 (neg2 b620) (neg2 b62)
  have b504 : ¬ v 504 := u2x0 h.g29.c2519 (neg2 b66)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d7774 v h) (neg2 b52) (neg2 b582) (neg2 b49) (neg2 b62) (neg2 b171)
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b64 : ¬ v 64 := u3x1 h.g39.c3525 (neg2 b620) b54
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b14 : ¬ v 14 := u9x0 (d7782 v h) b560 (neg2 b31) (neg2 b46) (neg2 b582) (neg2 b94) b292 (neg2 b62) (neg2 b171)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b409 : v 409 := u5x3 h.g24.c2148 b15 b407 b408 b410
  have b32 : v 32 := u5x0 h.g29.c2526 b503 b504 b505 b506
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g5.c476 (neg2 b31) (neg2 b32) (neg2 b47) (neg2 b48)

theorem d7784 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 52 ∨ ¬ v 554 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  have b54 : ¬ v 54 := u6x0 (d7774 v h) (neg2 b52) (neg2 b582) (neg2 b49) (neg2 b62) (neg2 b171)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b31 : v 31 := u3x2 h.g32.c2823 (neg2 b554) (neg2 b359)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b47 : ¬ v 47 := u4x3 h.g5.c474 (neg2 b30) (neg2 b31) (neg2 b46)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7785 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 552 ∨ v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b90 : ¬ v 90 := u9x0 (d7780 v h) b209 b552 b553 b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b364 : v 364 := u10x1 (d7769 v h) b362 b209 b552 b553 b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b87 : v 87 := u8x0 (d7783 v h) (neg2 b364) b209 b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b593 : ¬ v 593 := u5x0 (d7764 v h) (neg2 b353) (neg2 b49) (neg2 b62) (neg2 b171)
  have b281 : v 281 := u4x0 (d7765 v h) (neg2 b353) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b620 : v 620 := u4x3 (d4247 v h) (neg2 b104) b621 b619
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b52 : v 52 := u3x2 h.g39.c3523 (neg2 b620) (neg2 b62)
  have b504 : ¬ v 504 := u2x0 h.g29.c2519 (neg2 b66)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b582 : ¬ v 582 := u6x0 (d7784 v h) (neg2 b52) (neg2 b554) (neg2 b49) (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b592 : ¬ v 592 := u13x0 (d7767 v h) (neg2 b554) b223 b218 (neg2 b49) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b68) (neg2 b17) (neg2 b62) (neg2 b79)
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b358 : v 358 := u5x0 (d4239 v h) (neg2 b353) b357 b354 b355
  have b12 : v 12 := u16x0 (d7768 v h) b8 b504 (neg2 b358) (neg2 b353) b218 (neg2 b49) b432 (neg2 b3) b412 b216 b408 (neg2 b5) (neg2 b6) b215 (neg2 b79)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b446 : ¬ v 446 := u3x0 h.g26.c2321 (neg2 b353) b22
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  have b30 : v 30 := u3x2 h.g21.c1928 (neg2 b358) (neg2 b101)
  have b56 : ¬ v 56 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b49)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b27 : ¬ v 27 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b30)
  have b47 : ¬ v 47 := u4x3 h.g5.c474 (neg2 b30) (neg2 b31) (neg2 b46)
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b32 : v 32 := u5x0 h.g29.c2526 b503 b504 b505 b506
  have b335 : ¬ v 335 := u3x1 h.g32.c2820 (neg2 b554) b27
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b23 : ¬ v 23 := u4x0 h.g4.c336 (neg2 b24) (neg2 b31) (neg2 b32)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  exact u5x5 h.g27.c2389 b23 b467 b468 b469 b470

theorem d7786 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ v 94 ∨ ¬ v 209 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b90 : ¬ v 90 := u5x1 (d7771 v h) (neg2 b554) (neg2 b49) (neg2 b62) (neg2 b171)
  have b592 : ¬ v 592 := u13x0 (d7767 v h) (neg2 b554) b223 b218 (neg2 b49) (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b68) (neg2 b17) (neg2 b62) (neg2 b79)
  have b593 : ¬ v 593 := u5x0 (d7764 v h) (neg2 b353) (neg2 b49) (neg2 b62) (neg2 b171)
  have b368 : ¬ v 368 := u2x0 h.g22.c2001 b90
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b358 : v 358 := u5x0 (d4239 v h) (neg2 b353) b357 b354 b355
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b30 : v 30 := u3x2 h.g21.c1928 (neg2 b358) (neg2 b101)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b25 : ¬ v 25 := u4x0 h.g5.c480 (neg2 b29) (neg2 b49) (neg2 b53)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b323 : ¬ v 323 := u3x1 h.g32.c2818 (neg2 b554) b25
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d7787 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 222 ∨ v 217 ∨ v 223 ∨ v 218 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 216 ∨ v 220 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d7788 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 222 ∨ v 212 ∨ v 223 ∨ v 213 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 210 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d7789 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 209 ∨ v 552 ∨ v 553 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b554 : ¬ v 554 := u6x0 (d7786 v h) b94 (neg2 b209) (neg2 b49) (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b16 : ¬ v 16 := u15x0 (d7788 v h) b222 b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u11x11 (d6346 v h) b87 b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)

theorem d7790 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 582 ∨ ¬ v 94 ∨ ¬ v 209 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b52 : v 52 := u3x2 h.g12.c1056 (neg2 b209) (neg2 b104)
  have b292 : ¬ v 292 := u3x0 h.g16.c1422 (neg2 b104) b51
  have b620 : v 620 := u4x3 (d4247 v h) (neg2 b104) b621 b619
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d7774 v h) (neg2 b52) (neg2 b582) (neg2 b49) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g39.c3525 (neg2 b620) b54
  have b44 : v 44 := u6x0 (d7773 v h) b8 b20 (neg2 b582) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b47 : ¬ v 47 := u4x3 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44)
  have b14 : ¬ v 14 := u9x0 (d7782 v h) b560 (neg2 b31) (neg2 b46) (neg2 b582) (neg2 b94) b292 (neg2 b62) (neg2 b171)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  exact u5x5 h.g25.c2263 b14 b435 b436 b437 b438

theorem d7791 (v : Nat → Prop) (h : Inputs v) : v 552 ∨ v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : ¬ v 552 := fun z => rejected (Or.inl z)
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b209 : v 209 := u8x0 (d7785 v h) b552 b553 b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b94 : v 94 := u7x0 (d7789 v h) (neg2 b209) b552 b553 (neg2 b49) (neg2 b62) (neg2 b171)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b364 : ¬ v 364 := u7x0 (d7790 v h) (neg2 b582) (neg2 b94) (neg2 b209) (neg2 b49) (neg2 b62) (neg2 b171)
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  have b90 : v 90 := u2x1 h.g22.c1955 (neg2 b362)
  have b554 : ¬ v 554 := u5x0 (d7771 v h) (neg2 b90) (neg2 b49) (neg2 b62) (neg2 b171)
  have b87 : v 87 := u8x3 (d7779 v h) (neg2 b281) (neg2 b582) (neg2 b94) (neg2 b90) (neg2 b49) (neg2 b62) (neg2 b171)
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d7793 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 582 ∨ ¬ v 552 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b54 : ¬ v 54 := u6x0 (d7774 v h) (neg2 b52) (neg2 b582) (neg2 b49) (neg2 b62) (neg2 b171)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b44 : v 44 := u6x0 (d7773 v h) b8 b20 (neg2 b582) (neg2 b62) (neg2 b171)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b293 : ¬ v 293 := u12x6 (d7723 v h) (neg2 b582) (neg2 b17) b25 (neg2 b3) (neg2 b2) (neg2 b5) b392 b412 (neg2 b18) (neg2 b6) (neg2 b79)
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  exact u5x5 h.g28.c2504 b30 b495 b496 b497 b498

theorem d7794 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 552 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b52 : ¬ v 52 := u6x0 (d7793 v h) (neg2 b582) (neg2 b552) (neg2 b49) (neg2 b62) (neg2 b171)
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  exact u5x5 (d4240 v h) b362 (neg2 b359) b364 b361 b360

theorem d7795 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 466 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b54 : v 54 := u4x1 (d7775 v h) b46 (neg2 b62) (neg2 b171)
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49) (neg2 b54)

theorem d7796 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 52 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 424 ∨ v 392 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d7797 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 476 ∨ ¬ v 28 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b36 : ¬ v 36 := u10x4 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b28)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  exact u9x9 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21 b29

theorem d7798 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 344 ∨ v 52 ∨ ¬ v 28 ∨ v 50 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b8 : ¬ v 8 := u11x0 (d7797 v h) b476 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b593 : ¬ v 593 := u3x0 h.g37.c3232 (neg2 b281) b50
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  exact u6x6 h.g20.c1795 (neg2 b341) b342 b343 b344 b345 b346

theorem d7799 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 554 ∨ v 217 ∨ v 222 ∨ v 291 ∨ ¬ v 476 ∨ v 592 ∨ v 426 ∨ v 223 ∨ v 218 ∨ v 213 ∨ v 553 ∨ v 50 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 424 ∨ v 336 ∨ v 288 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b593 : ¬ v 593 := u3x0 h.g37.c3232 (neg2 b281) b50
  have b212 : v 212 := u15x2 (d7788 v h) (neg2 b16) b222 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b27 : ¬ v 27 := u7x5 (d5520 v h) (neg2 b212) b554 (neg2 b476) b553 b551 (neg2 b5)
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d7800 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 590 ∨ v 52 ∨ v 223 ∨ v 218 ∨ v 213 ∨ ¬ v 28 ∨ ¬ v 64 ∨ v 553 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44)
  have b588 : ¬ v 588 := u3x0 h.g36.c3186 (neg2 b64) b46
  have b54 : v 54 := u4x1 (d7775 v h) b46 (neg2 b62) (neg2 b171)
  have b466 : v 466 := u5x1 (d7795 v h) b46 (neg2 b49) (neg2 b62) (neg2 b171)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b25 : ¬ v 25 := u4x0 h.g5.c481 (neg2 b30) (neg2 b49) (neg2 b54)
  have b353 : ¬ v 353 := u2x1 h.g27.c2376 (neg2 b466)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b8 : v 8 := u28x0 (d7799 v h) b554 b217 b222 b291 (neg2 b476) b592 b426 b223 b218 b213 b553 b50 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b424 b336 b288 (neg2 b79)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b87 : v 87 := u11x0 (d6346 v h) b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b278 : ¬ v 278 := u3x0 h.g15.c1316 (neg2 b87) b25
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b280 : v 280 := u6x5 h.g14.c1288 (neg2 b275) b276 b277 b278 b279
  exact u3x3 h.g15.c1330 (neg2 b280) (neg2 b101) b25

theorem d7801 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 52 ∨ ¬ v 28 ∨ v 50 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b8 : ¬ v 8 := u11x0 (d7797 v h) b476 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b344 : v 344 := u13x1 (d7798 v h) b476 b52 (neg2 b28) b50 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b90 : v 90 := u2x1 h.g20.c1819 (neg2 b344)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2935 (neg2 b565) (neg2 b281) b50

theorem d7802 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 223 ∨ v 218 ∨ v 213 ∨ ¬ v 28 ∨ ¬ v 64 ∨ v 553 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b476 : v 476 := u12x0 (d7801 v h) b52 (neg2 b28) b50 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b590 : v 590 := u12x1 (d7800 v h) (neg2 b476) b52 b223 b218 b213 (neg2 b28) (neg2 b64) b553 (neg2 b49) (neg2 b62) (neg2 b171)
  have b46 : ¬ v 46 := u4x3 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44)
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b54 : v 54 := u4x1 (d7775 v h) b46 (neg2 b62) (neg2 b171)
  have b466 : v 466 := u5x1 (d7795 v h) b46 (neg2 b49) (neg2 b62) (neg2 b171)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b335 : v 335 := u2x1 h.g27.c2375 (neg2 b466)
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  have b43 : v 43 := u3x2 h.g36.c3200 (neg2 b590) (neg2 b335)
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u3x3 h.g36.c3199 (neg2 b590) (neg2 b329) b42

theorem d7803 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ ¬ v 335 ∨ ¬ v 329 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b590 : v 590 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u3x2 h.g36.c3199 (neg2 b590) (neg2 b329)
  have b43 : v 43 := u3x2 h.g36.c3200 (neg2 b590) (neg2 b335)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d7804 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 279 ∨ ¬ v 329 ∨ v 616 ∨ v 560 ∨ ¬ v 46 ∨ v 402 ∨ v 277 ∨ v 400 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 276 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b618 : ¬ v 618 := u3x0 h.g39.c3496 (neg2 b329) b42
  have b562 : ¬ v 562 := u3x0 h.g33.c2902 (neg2 b329) b42
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d7805 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 8 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b54 : ¬ v 54 := u4x3 h.g5.c496 (neg2 b28) (neg2 b30) (neg2 b52)
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b44 : ¬ v 44 := u4x2 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b46)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b43 : ¬ v 43 := u13x0 (d7804 v h) b279 (neg2 b329) b616 b560 (neg2 b46) b402 b277 b400 (neg2 b2) (neg2 b5) b276 (neg2 b79)
  have b618 : ¬ v 618 := u3x0 h.g39.c3497 (neg2 b335) b43
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7806 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 562 ∨ v 618 ∨ v 590 ∨ ¬ v 293 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inl z))
  have b618 : ¬ v 618 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d7807 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 52 ∨ v 223 ∨ v 218 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  exact u12x12 (d7787 v h) (neg2 b52) b222 b217 b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221

theorem d7808 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 52 ∨ v 223 ∨ v 218 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 216 ∨ v 220 ∨ v 215 ∨ ¬ v 17 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  exact u12x12 (d7787 v h) (neg2 b52) b222 b217 b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221

theorem d7809 (v : Nat → Prop) (h : Inputs v) : v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b553 : ¬ v 553 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b552 : v 552 := u7x0 (d7791 v h) b553 b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b582 : ¬ v 582 := u5x0 (d7794 v h) (neg2 b552) (neg2 b49) (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b52 : v 52 := u10x0 (d7802 v h) b223 b218 b213 (neg2 b28) (neg2 b64) b553 (neg2 b49) (neg2 b62) (neg2 b171)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b11 : ¬ v 11 := u15x0 (d7807 v h) (neg2 b52) b223 b218 (neg2 b49) (neg2 b3) b216 (neg2 b2) (neg2 b5) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b221
  have b54 : ¬ v 54 := u11x0 (d7808 v h) (neg2 b52) b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b497 : v 497 := u5x3 h.g28.c2504 b30 b495 b496 b498
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b293 : v 293 := u2x1 h.g28.c2498 (neg2 b497)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b341 : ¬ v 341 := u5x0 (d7725 v h) (neg2 b2) (neg2 b293) b135 (neg2 b171)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u2x2 h.g28.c2442 (neg2 b478) b341

theorem d7810 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 11 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b553 : v 553 := u6x0 (d7809 v h) b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b465 : ¬ v 465 := u2x0 h.g27.c2373 (neg2 b305)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  have b54 : v 54 := u2x1 h.g27.c2377 (neg2 b466)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b582 : ¬ v 582 := u6x2 (d7774 v h) (neg2 b54) (neg2 b52) (neg2 b49) (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  exact u12x12 (d7787 v h) (neg2 b52) b222 b217 b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221

theorem d7811 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ v 426 ∨ ¬ v 553 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 424 ∨ v 423 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b423 : ¬ v 423 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b25) (neg2 b28)
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d7812 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 394 ∨ ¬ v 11 ∨ ¬ v 553 ∨ v 580 ∨ v 581 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 373 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 392 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b275 : ¬ v 275 := u3x1 h.g32.c2810 (neg2 b553) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b94 : v 94 := u13x2 (d7755 v h) (neg2 b11) (neg2 b7) (neg2 b3) b216 (neg2 b2) (neg2 b5) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b221
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d7813 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u6x0 (d7809 v h) b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b52 : ¬ v 52 := u7x0 (d7810 v h) (neg2 b11) b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b25 : v 25 := u18x0 (d7812 v h) b394 (neg2 b11) (neg2 b553) b580 b581 (neg2 b3) b216 (neg2 b2) (neg2 b5) b373 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b392 (neg2 b79)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b287 : ¬ v 287 := u3x1 h.g32.c2812 (neg2 b553) b27
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d7814 (v : Nat → Prop) (h : Inputs v) : v 580 ∨ v 581 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : ¬ v 580 := fun z => rejected (Or.inl z)
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b553 : v 553 := u6x0 (d7809 v h) b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b11 : ¬ v 11 := u6x0 (d7813 v h) b580 b581 (neg2 b49) (neg2 b62) (neg2 b171)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b16 : ¬ v 16 := u15x0 (d7788 v h) b222 b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x0 h.g12.c1084 b215 b216 b217 b218 b219
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d7815 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 553 ∨ ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 392 ∨ v 391 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b275 : ¬ v 275 := u3x1 h.g32.c2810 (neg2 b553) b25
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d7816 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 7 ∨ ¬ v 553 ∨ ¬ v 28 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 424 ∨ v 392 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b25 : ¬ v 25 := u9x0 (d7811 v h) (neg2 b28) b426 (neg2 b553) (neg2 b3) (neg2 b18) (neg2 b17) b424 b423
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  exact u3x3 h.g32.c2810 (neg2 b553) (neg2 b275) b25

theorem d7817 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 212 ∨ ¬ v 54 ∨ ¬ v 553 ∨ ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 424 ∨ v 392 ∨ v 306 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b8 : ¬ v 8 := u9x0 (d7815 v h) (neg2 b553) (neg2 b28) (neg2 b49) (neg2 b3) (neg2 b5) (neg2 b6) b392 b391
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b52 : v 52 := u10x0 (d7816 v h) b7 (neg2 b553) (neg2 b28) (neg2 b3) (neg2 b18) (neg2 b17) b424 b392 (neg2 b378)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b101 : v 101 := u11x0 (d6283 v h) b220 b210 b221 b211 b212 b222 b20 (neg2 b18) b7 (neg2 b2)
  have b16 : ¬ v 16 := u15x0 (d6230 v h) b221 b211 b212 b222 b20 (neg2 b17) b220 b210 (neg2 b6) (neg2 b18) b7 (neg2 b5) (neg2 b3) (neg2 b2)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b94 : ¬ v 94 := u3x1 h.g17.c1549 (neg2 b309) b30
  exact u2x2 h.g12.c1078 (neg2 b218) b94

theorem d7818 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 414 ∨ ¬ v 54 ∨ ¬ v 553 ∨ ¬ v 28 ∨ ¬ v 65 ∨ ¬ v 49 ∨ ¬ v 3 ∨ v 216 ∨ v 404 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 373 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 424 ∨ v 392 ∨ v 306 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b8 : ¬ v 8 := u9x0 (d7815 v h) (neg2 b553) (neg2 b28) (neg2 b49) (neg2 b3) (neg2 b5) (neg2 b6) b392 b391
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b341 : ¬ v 341 := u5x0 (d7718 v h) (neg2 b414) (neg2 b375) (neg2 b5) (neg2 b6)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b7 : v 7 := u21x0 (d7817 v h) b212 (neg2 b54) (neg2 b553) (neg2 b28) (neg2 b49) (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b424 b392 b306 (neg2 b79)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b275 : ¬ v 275 := u3x1 h.g32.c2810 (neg2 b553) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2439 (neg2 b305) b30
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b13 : ¬ v 13 := u4x1 h.g0.c77 (neg2 b7) (neg2 b28) (neg2 b31)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  exact u5x5 h.g24.c2137 b13 b403 b404 b405 b406

theorem d7819 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 54 ∨ v 8 ∨ ¬ v 553 ∨ ¬ v 28 ∨ ¬ v 2 ∨ v 424 ∨ v 423 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b423 : ¬ v 423 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : ¬ v 52 := u4x2 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b54)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d7820 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 553 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b8 : ¬ v 8 := u9x0 (d7815 v h) (neg2 b553) (neg2 b28) (neg2 b49) (neg2 b3) (neg2 b5) (neg2 b6) b392 b391
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b49) (neg2 b54)
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b11 : v 11 := u24x0 (d7818 v h) (neg2 b414) (neg2 b54) (neg2 b553) (neg2 b28) (neg2 b65) (neg2 b49) (neg2 b3) b216 b404 (neg2 b2) (neg2 b5) b373 b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b424 b392 b306 (neg2 b79)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b7 : ¬ v 7 := u9x0 (d7819 v h) (neg2 b11) (neg2 b54) b8 (neg2 b553) (neg2 b28) (neg2 b2) b424 b423
  have b52 : v 52 := u10x0 (d7816 v h) b7 (neg2 b553) (neg2 b28) (neg2 b3) (neg2 b18) (neg2 b17) b424 b392 (neg2 b378)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b275 : ¬ v 275 := u3x1 h.g32.c2810 (neg2 b553) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2439 (neg2 b305) b30
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b470 : ¬ v 470 := u2x0 h.g27.c2388 b55
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b27 : ¬ v 27 := u4x2 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b31)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b287 : ¬ v 287 := u3x1 h.g32.c2812 (neg2 b553) b27
  have b469 : v 469 := u5x3 h.g27.c2389 b23 b467 b468 b470
  exact u2x2 h.g27.c2383 (neg2 b469) b287

theorem d7821 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b465 : ¬ v 465 := u2x0 h.g27.c2373 (neg2 b305)
  have b54 : ¬ v 54 := u6x0 (d7820 v h) (neg2 b553) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7822 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 8 ∨ v 20 ∨ v 7 ∨ ¬ v 11 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b16 : ¬ v 16 := u15x0 (d6230 v h) b221 b211 b212 b222 b20 (neg2 b17) b220 b210 (neg2 b6) (neg2 b18) b7 (neg2 b5) (neg2 b3) (neg2 b2)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u11x11 (d6346 v h) b87 b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)

theorem d7823 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 7 ∨ ¬ v 11 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b87 : v 87 := u17x0 (d7822 v h) b8 b20 b7 (neg2 b11) (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b323 : ¬ v 323 := u3x1 h.g32.c2818 (neg2 b554) b25
  have b478 : ¬ v 478 := u3x0 h.g28.c2447 (neg2 b353) b30
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7824 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 281 ∨ ¬ v 580 ∨ v 50 ∨ v 331 ∨ v 325 ∨ v 436 ∨ ¬ v 3 ∨ v 404 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b593 : ¬ v 593 := u3x0 h.g37.c3232 (neg2 b281) b50
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b476 : v 476 := u12x0 (d7801 v h) b52 (neg2 b28) b50 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7825 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 11 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b433 : v 433 := u5x3 h.g25.c2252 b12 b431 b432 b434
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b565 : ¬ v 565 := u3x0 h.g33.c2935 (neg2 b281) b50
  have b52 : v 52 := u16x0 (d7824 v h) (neg2 b281) (neg2 b580) b50 b331 b325 b436 (neg2 b3) b404 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b7 : v 7 := u7x1 (d7823 v h) (neg2 b52) (neg2 b11) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b94 : v 94 := u13x2 (d7755 v h) (neg2 b11) (neg2 b7) (neg2 b3) b216 (neg2 b2) (neg2 b5) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b221
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : ¬ v 101 := u3x1 h.g19.c1747 (neg2 b334) b26
  exact u10x10 (d7777 v h) b101 b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221

theorem d7826 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 54 ∨ ¬ v 11 ∨ ¬ v 580 ∨ v 50 ∨ v 331 ∨ v 325 ∨ v 436 ∨ ¬ v 3 ∨ v 404 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b52 : ¬ v 52 := u4x2 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b54)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b281 : ¬ v 281 := u16x1 (d7824 v h) b52 (neg2 b580) b50 b331 b325 b436 (neg2 b3) b404 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d7827 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 580 ∨ ¬ v 49 ∨ v 331 ∨ v 325 ∨ v 436 ∨ ¬ v 3 ∨ v 404 ∨ v 396 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b281 : ¬ v 281 := u16x1 (d7824 v h) b52 (neg2 b580) b50 b331 b325 b436 (neg2 b3) b404 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 h.g24.c2115 b9 b395 b396 b397 b398

theorem d7828 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : v 54 := u6x0 (d7825 v h) (neg2 b11) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b7 : v 7 := u7x1 (d7823 v h) (neg2 b52) (neg2 b11) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  exact u17x17 (d7826 v h) (neg2 b7) (neg2 b54) (neg2 b11) (neg2 b580) b50 b331 b325 b436 (neg2 b3) b404 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)

theorem d7829 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 26 ∨ ¬ v 46 ∨ ¬ v 275 ∨ v 402 ∨ v 560 ∨ v 552 ∨ v 25 ∨ v 8 ∨ v 20 ∨ v 553 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b43 : ¬ v 43 := u13x0 (d7804 v h) b279 (neg2 b329) b616 b560 (neg2 b46) b402 b277 b400 (neg2 b2) (neg2 b5) b276 (neg2 b79)
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b89 : v 89 := u2x1 h.g15.c1312 (neg2 b278)
  exact u4x4 (d4242 v h) (neg2 b89) b562 b559 b560

theorem d7830 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 44 ∨ v 26 ∨ v 609 ∨ v 477 ∨ v 552 ∨ v 8 ∨ v 20 ∨ v 553 ∨ ¬ v 580 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b609 : ¬ v 609 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b32 : ¬ v 32 := u6x2 (d7753 v h) (neg2 b31) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  exact u3x3 h.g35.c3105 (neg2 b580) (neg2 b66) b32

theorem d7831 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 7 ∨ ¬ v 52 ∨ ¬ v 28 ∨ v 404 ∨ v 403 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b403 : ¬ v 403 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b13 : ¬ v 13 := u4x1 h.g0.c77 (neg2 b7) (neg2 b28) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  exact u5x5 h.g24.c2137 b13 b403 b404 b405 b406

theorem d7832 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 402 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b11 : ¬ v 11 := u5x0 (d7828 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b500 : ¬ v 500 := u2x0 h.g28.c2508 (neg2 b65)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b44 : v 44 := u13x0 (d7829 v h) b26 (neg2 b46) (neg2 b275) b402 b560 b552 b25 b8 b20 b553 (neg2 b62) (neg2 b171)
  have b329 : ¬ v 329 := u12x0 (d7830 v h) (neg2 b44) b26 b609 b477 b552 b8 b20 b553 (neg2 b580) (neg2 b62) (neg2 b171)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b31 : ¬ v 31 := u7x0 (d7831 v h) (neg2 b44) (neg2 b7) (neg2 b52) (neg2 b28) b404 b403
  have b502 : v 502 := u5x4 h.g29.c2515 b31 b499 b500 b501
  have b55 : v 55 := u2x1 h.g29.c2514 (neg2 b502)
  have b47 : ¬ v 47 := u4x1 h.g6.c581 (neg2 b44) (neg2 b52) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b49) (neg2 b55)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  exact u8x8 (d5373 v h) (neg2 b65) b477 b435 b475 b437 b31 b26 b14

theorem d7833 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 501 ∨ v 26 ∨ ¬ v 44 ∨ v 477 ∨ ¬ v 52 ∨ ¬ v 65 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b500 : ¬ v 500 := u2x0 h.g28.c2508 (neg2 b65)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b502 : v 502 := u5x4 h.g29.c2515 b31 b499 b500 b501
  have b55 : v 55 := u2x1 h.g29.c2514 (neg2 b502)
  have b47 : ¬ v 47 := u4x1 h.g6.c581 (neg2 b44) (neg2 b52) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b49) (neg2 b55)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  exact u8x8 (d5373 v h) (neg2 b65) b477 b435 b475 b437 b31 b26 b14

theorem d7834 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 44 ∨ ¬ v 275 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b329 : ¬ v 329 := u12x0 (d7830 v h) (neg2 b44) b26 b609 b477 b552 b8 b20 b553 (neg2 b580) (neg2 b62) (neg2 b171)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b31 : v 31 := u10x0 (d7833 v h) b501 b26 (neg2 b44) b477 (neg2 b52) (neg2 b65) (neg2 b49) (neg2 b3) (neg2 b79)
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7835 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 28 ∨ ¬ v 18 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b55 : ¬ v 55 := u4x3 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b52)
  have b47 : ¬ v 47 := u4x3 h.g5.c469 (neg2 b28) (neg2 b31) (neg2 b44)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b470 : ¬ v 470 := u2x0 h.g27.c2388 b55
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  exact u5x5 h.g27.c2389 b23 b467 b468 b469 b470

theorem d7836 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 275 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b500 : ¬ v 500 := u2x0 h.g28.c2508 (neg2 b65)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b467 : ¬ v 467 := u2x0 h.g27.c2380 (neg2 b381)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b468 : ¬ v 468 := u2x0 h.g27.c2381 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b26 : v 26 := u7x0 (d7834 v h) (neg2 b44) (neg2 b275) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b31 : ¬ v 31 := u7x0 (d7835 v h) (neg2 b26) (neg2 b44) (neg2 b52) (neg2 b28) (neg2 b18) (neg2 b171)
  have b476 : ¬ v 476 := u3x0 h.g28.c2432 (neg2 b65) b31
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b293 : ¬ v 293 := u5x2 (d7725 v h) (neg2 b341) (neg2 b2) b135 (neg2 b171)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b502 : v 502 := u5x4 h.g29.c2515 b31 b499 b500 b501
  have b55 : v 55 := u2x1 h.g29.c2514 (neg2 b502)
  have b47 : ¬ v 47 := u4x1 h.g6.c581 (neg2 b44) (neg2 b52) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b49) (neg2 b55)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  exact u5x5 h.g27.c2389 b23 b467 b468 b469 b470

theorem d7837 (v : Nat → Prop) (h : Inputs v) : v 402 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b402 : ¬ v 402 := fun z => rejected (Or.inl z)
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u5x0 (d7828 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b7 : ¬ v 7 := u6x0 (d7832 v h) b402 (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b44 : ¬ v 44 := u6x0 (d7836 v h) (neg2 b275) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b562 : ¬ v 562 := u5x0 (d7741 v h) (neg2 b323) (neg2 b6) (neg2 b335) (neg2 b3)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d7838 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b402 : v 402 := u5x0 (d7837 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b323 : v 323 := u2x1 h.g24.c2123 (neg2 b402)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : ¬ v 209 := u7x1 (d7789 v h) b94 b552 b553 (neg2 b49) (neg2 b62) (neg2 b171)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d7839 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b553 : ¬ v 553 := u5x0 (d7821 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u16x0 (d7827 v h) (neg2 b580) (neg2 b49) b331 b325 b436 (neg2 b3) b404 b396 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b49) (neg2 b52)
  have b25 : ¬ v 25 := u4x0 h.g5.c479 (neg2 b28) (neg2 b49) (neg2 b52)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : ¬ v 64 := u3x1 h.g35.c3104 (neg2 b580) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b11 : ¬ v 11 := u5x0 (d7828 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b402 : v 402 := u5x0 (d7837 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b323 : v 323 := u2x1 h.g24.c2123 (neg2 b402)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b94 : v 94 := u5x0 (d7838 v h) (neg2 b580) (neg2 b49) (neg2 b62) (neg2 b171)
  have b309 : ¬ v 309 := u3x0 h.g17.c1549 (neg2 b94) b30
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b90 : v 90 := u2x1 h.g19.c1684 (neg2 b326)
  exact u4x4 (d4243 v h) b565 (neg2 b90) b563 b564

theorem d7840 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 52 ∨ ¬ v 54 ∨ v 562 ∨ v 590 ∨ ¬ v 323 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b497 : v 497 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2498 (neg2 b497)
  have b46 : v 46 := u2x1 h.g28.c2500 (neg2 b497)
  have b44 : ¬ v 44 := u4x0 h.g6.c580 (neg2 b46) (neg2 b52) (neg2 b54)
  have b41 : ¬ v 41 := u4x0 h.g6.c565 (neg2 b46) (neg2 b49) (neg2 b54)
  have b618 : v 618 := u7x2 (d7806 v h) b44 b562 b590 (neg2 b293) (neg2 b62) (neg2 b79)
  exact u3x3 h.g39.c3495 (neg2 b618) (neg2 b323) b41

theorem d7841 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 497 ∨ ¬ v 90 ∨ v 498 ∨ ¬ v 581 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b305 : ¬ v 305 := u3x1 h.g35.c3112 (neg2 b581) b30
  have b496 : v 496 := u5x2 h.g28.c2504 b30 b495 b497 b498
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b64 : ¬ v 64 := u2x1 h.g28.c2497 (neg2 b496)
  have b564 : v 564 := u4x3 (d4243 v h) b565 (neg2 b90) b563
  exact u2x2 h.g33.c2924 (neg2 b564) b64

theorem d7842 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 90 ∨ ¬ v 101 ∨ v 25 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b341 : ¬ v 341 := u5x0 (d7718 v h) (neg2 b414) (neg2 b375) (neg2 b5) (neg2 b6)
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b562 : ¬ v 562 := u5x0 (d7741 v h) (neg2 b323) (neg2 b6) (neg2 b335) (neg2 b3)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b497 : ¬ v 497 := u9x0 (d7840 v h) (neg2 b52) (neg2 b54) b562 b590 (neg2 b323) (neg2 b49) (neg2 b62) (neg2 b79)
  have b30 : v 30 := u6x0 (d7841 v h) b497 (neg2 b90) b498 (neg2 b581) (neg2 b79)
  have b28 : ¬ v 28 := u4x0 h.g5.c496 (neg2 b30) (neg2 b52) (neg2 b54)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b31 : v 31 := u3x2 h.g38.c3410 (neg2 b609) (neg2 b311)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b473 : ¬ v 473 := u2x0 h.g27.c2395 (neg2 b317)
  have b32 : v 32 := u3x2 h.g35.c3113 (neg2 b581) (neg2 b317)
  have b56 : ¬ v 56 := u4x3 h.g6.c503 (neg2 b30) (neg2 b32) (neg2 b54)
  have b24 : ¬ v 24 := u7x0 (d7752 v h) b469 (neg2 b31) b441 (neg2 b32) (neg2 b62) (neg2 b171)
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  exact u5x5 h.g27.c2400 b24 b471 b472 b473 b474

theorem d7843 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 90 ∨ v 20 ∨ v 51 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  exact u3x3 h.g33.c2936 (neg2 b565) (neg2 b287) b51

theorem d7844 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 401 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inl z))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b465 : v 465 := u5x3 h.g27.c2378 b22 b463 b464 b466
  have b433 : v 433 := u5x3 h.g25.c2252 b12 b431 b432 b434
  have b287 : v 287 := u2x1 h.g27.c2372 (neg2 b465)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b27 : v 27 := u3x2 h.g35.c3109 (neg2 b581) (neg2 b287)
  have b26 : v 26 := u3x2 h.g35.c3108 (neg2 b581) (neg2 b281)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7845 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 8 ∨ v 327 ∨ v 87 ∨ v 25 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b54 : v 54 := u5x0 (d7844 v h) b401 (neg2 b581) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b49) (neg2 b52)
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b90 : ¬ v 90 := u8x2 (d7842 v h) (neg2 b52) (neg2 b54) (neg2 b101) b25 (neg2 b49) (neg2 b62) (neg2 b171)
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u2x2 h.g19.c1684 (neg2 b326) b90

theorem d7846 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 327 ∨ v 87 ∨ v 25 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b52 : ¬ v 52 := u8x0 (d7845 v h) b8 b327 b87 b25 (neg2 b49) (neg2 b62) (neg2 b171)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b90 : ¬ v 90 := u6x1 (d7843 v h) b52 b20 b51 (neg2 b62) (neg2 b171)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d7847 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 393 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 392 ∨ v 391 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d7848 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 552 ∨ v 553 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b8 : ¬ v 8 := u8x0 (d7847 v h) b393 (neg2 b49) (neg2 b3) (neg2 b5) (neg2 b6) b392 b391
  have b327 : v 327 := u7x1 (d7846 v h) b8 b87 b25 (neg2 b49) (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u3x1 h.g19.c1695 (neg2 b327) b25
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b209 : ¬ v 209 := u7x1 (d7789 v h) b94 b552 b553 (neg2 b49) (neg2 b62) (neg2 b171)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d7850 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 311 ∨ v 436 ∨ v 404 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7851 (v : Nat → Prop) (h : Inputs v) : v 552 ∨ v 553 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : ¬ v 552 := fun z => rejected (Or.inl z)
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b49) (neg2 b55)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b49) (neg2 b55)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b25 : v 25 := u6x0 (d7848 v h) b552 b553 (neg2 b49) (neg2 b62) (neg2 b171)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b52 : ¬ v 52 := u12x0 (d7787 v h) b222 b217 b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d7852 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 581 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 424 ∨ v 423 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b423 : ¬ v 423 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b52 : ¬ v 52 := u4x3 h.g5.c479 (neg2 b25) (neg2 b28) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b25) (neg2 b28)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  exact u5x5 h.g25.c2230 b8 b423 b424 b425 b426

theorem d7853 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b49) (neg2 b55)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b49) (neg2 b55)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b25 : ¬ v 25 := u9x0 (d7852 v h) (neg2 b28) (neg2 b581) (neg2 b49) (neg2 b3) (neg2 b18) (neg2 b17) b424 b423
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b8 : ¬ v 8 := u8x0 (d7847 v h) b393 (neg2 b49) (neg2 b3) (neg2 b5) (neg2 b6) b392 b391
  have b54 : v 54 := u5x0 (d7844 v h) b401 (neg2 b581) (neg2 b62) (neg2 b171)
  have b52 : ¬ v 52 := u11x1 (d7808 v h) (neg2 b54) b223 b218 (neg2 b49) (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  exact u3x3 h.g35.c3108 (neg2 b581) (neg2 b281) b26

theorem d7854 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b580 : ¬ v 580 := u4x0 (d7839 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b581 : v 581 := u5x1 (d7814 v h) b580 (neg2 b49) (neg2 b62) (neg2 b171)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b28 : ¬ v 28 := u4x0 (d7853 v h) (neg2 b49) (neg2 b62) (neg2 b171)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b553 : v 553 := u5x1 (d7851 v h) b552 (neg2 b49) (neg2 b62) (neg2 b171)
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b31 : v 31 := u3x2 h.g32.c2815 (neg2 b553) (neg2 b311)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b30 : v 30 := u3x2 h.g35.c3112 (neg2 b581) (neg2 b305)
  have b54 : v 54 := u5x0 (d7844 v h) b401 (neg2 b581) (neg2 b62) (neg2 b171)
  exact u4x4 h.g6.c502 (neg2 b30) (neg2 b31) (neg2 b54) (neg2 b55)

theorem d7855 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 581 := by
  apply Classical.byContradiction
  intro rejected
  have b553 : v 553 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b31 : v 31 := u3x2 h.g32.c2815 (neg2 b553) (neg2 b311)
  have b30 : v 30 := u3x2 h.g35.c3112 (neg2 b581) (neg2 b305)
  exact u4x4 h.g6.c502 (neg2 b30) (neg2 b31) (neg2 b54) (neg2 b55)

theorem d7856 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 8 ∨ v 393 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b26 : v 26 := u3x2 h.g35.c3108 (neg2 b581) (neg2 b281)
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u3x3 h.g35.c3109 (neg2 b581) (neg2 b287) b27

theorem d7857 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 314 ∨ v 222 ∨ v 212 ∨ ¬ v 414 ∨ ¬ v 31 ∨ ¬ v 476 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b16 : ¬ v 16 := u15x0 (d7788 v h) b222 b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b316 : v 316 := u5x3 (d4237 v h) b314 (neg2 b311) b312 b313
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b616 : v 616 := u4x3 (d4246 v h) (neg2 b103) b618 b615
  have b66 : v 66 := u2x1 h.g39.c3476 (neg2 b616)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b56 : ¬ v 56 := u4x3 h.g6.c504 (neg2 b31) (neg2 b32) (neg2 b55)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  exact u5x5 h.g27.c2400 b24 b471 b472 b473 b474

theorem d7858 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 223 ∨ v 441 ∨ v 314 ∨ v 222 ∨ v 212 ∨ ¬ v 414 ∨ ¬ v 31 ∨ ¬ v 476 ∨ ¬ v 55 ∨ ¬ v 311 ∨ v 440 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 210 ∨ v 312 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b16 : ¬ v 16 := u15x0 (d7788 v h) b222 b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b316 : v 316 := u5x3 (d4237 v h) b314 (neg2 b311) b312 b313
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  have b616 : v 616 := u4x3 (d4246 v h) (neg2 b103) b618 b615
  have b32 : ¬ v 32 := u4x1 h.g6.c504 (neg2 b31) (neg2 b55) (neg2 b56)
  have b66 : v 66 := u2x1 h.g39.c3476 (neg2 b616)
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d7859 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 8 ∨ v 441 ∨ v 26 ∨ v 314 ∨ v 284 ∨ v 222 ∨ v 217 ∨ v 212 ∨ ¬ v 414 ∨ v 332 ∨ ¬ v 31 ∨ ¬ v 476 ∨ ¬ v 55 ∨ ¬ v 311 ∨ v 283 ∨ v 331 ∨ v 440 ∨ ¬ v 3 ∨ v 412 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 330 ∨ v 312 ∨ v 282 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b13 : v 13 := u23x0 (d7858 v h) b223 b441 b314 b222 b212 (neg2 b414) (neg2 b31) (neg2 b476) (neg2 b55) (neg2 b311) b440 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b58) b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b312 (neg2 b79)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b213 : v 213 := u15x4 (d7788 v h) (neg2 b16) b222 b212 b223 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b94 : ¬ v 94 := u12x5 (d5172 v h) b26 b284 b332 b286 b334 b283 b331 b412 b411 b330 b282
  exact u2x2 h.g12.c1064 (neg2 b213) b94

theorem d7860 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 314 ∨ v 284 ∨ v 87 ∨ v 25 ∨ v 332 ∨ v 326 ∨ ¬ v 31 ∨ ¬ v 476 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b26 : ¬ v 26 := u10x0 (d7857 v h) b314 b222 b212 (neg2 b414) (neg2 b31) (neg2 b476) (neg2 b581) (neg2 b62) (neg2 b171)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b52 : v 52 := u6x0 (d7856 v h) b8 b393 (neg2 b581) (neg2 b62) (neg2 b171)
  have b223 : v 223 := u34x0 (d7859 v h) b8 b441 b26 b314 b284 b222 b217 b212 (neg2 b414) b332 (neg2 b31) (neg2 b476) (neg2 b55) (neg2 b311) b283 b331 b440 (neg2 b3) b412 b216 (neg2 b2) (neg2 b5) (neg2 b58) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b330 b312 b282 (neg2 b79)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b20 : ¬ v 20 := u4x0 h.g5.c413 (neg2 b23) (neg2 b52) (neg2 b55)
  have b328 : v 328 := u6x5 h.g18.c1660 (neg2 b323) b324 b325 b326 b327
  have b101 : v 101 := u10x0 (d7777 v h) b8 b20 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  exact u3x3 h.g19.c1702 (neg2 b328) (neg2 b101) b25

theorem d7861 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 332 ∨ v 326 ∨ v 560 ∨ v 556 ∨ v 557 ∨ ¬ v 31 ∨ v 553 ∨ ¬ v 476 ∨ v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b557 : ¬ v 557 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b555 : ¬ v 555 := u2x0 h.g32.c2829 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b562 : ¬ v 562 := u5x0 (d7741 v h) (neg2 b323) (neg2 b6) (neg2 b335) (neg2 b3)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b26 : ¬ v 26 := u10x0 (d7857 v h) b314 b222 b212 (neg2 b414) (neg2 b31) (neg2 b476) (neg2 b581) (neg2 b62) (neg2 b171)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  have b558 : ¬ v 558 := u2x0 h.g33.c2858 b353
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b8 : v 8 := u12x0 (d7860 v h) b314 b284 b87 b25 b332 b326 (neg2 b31) (neg2 b476) (neg2 b581) (neg2 b62) (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b16 : ¬ v 16 := u15x0 (d6230 v h) b221 b211 b212 b222 b20 (neg2 b17) b220 b210 (neg2 b6) (neg2 b18) b7 (neg2 b5) (neg2 b3) (neg2 b2)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b14 : ¬ v 14 := u4x1 h.g3.c301 (neg2 b8) (neg2 b52) (neg2 b55)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  exact u6x6 h.g14.c1222 b10 b250 b251 b252 b253 b254

theorem d7862 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 476 ∨ v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b553 : ¬ v 553 := u4x0 (d7855 v h) (neg2 b54) (neg2 b55) (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b30 : ¬ v 30 := u4x0 h.g6.c502 (neg2 b31) (neg2 b54) (neg2 b55)
  have b305 : ¬ v 305 := u3x1 h.g35.c3112 (neg2 b581) b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b557 : ¬ v 557 := u2x0 h.g33.c2850 b305
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b25 : v 25 := u13x0 (d7861 v h) b332 b326 b560 b556 b557 (neg2 b31) b553 (neg2 b476) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g3.c314 (neg2 b17) (neg2 b25) (neg2 b31)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b8 : v 8 := u34x1 (d7859 v h) b223 b441 b26 b314 b284 b222 b217 b212 (neg2 b414) b332 (neg2 b31) (neg2 b476) (neg2 b55) (neg2 b311) b283 b331 b440 (neg2 b3) b412 b216 (neg2 b2) (neg2 b5) (neg2 b58) b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b330 b312 b282 (neg2 b79)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u8x8 (d6917 v h) b287 b459 b21 b455 b61 b20 (neg2 b10) (neg2 b8)

theorem d7863 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 101 ∨ v 87 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u10x10 (d6227 v h) b101 b221 b211 b212 b222 b20 (neg2 b62) (neg2 b18) b7 (neg2 b2)

theorem d7864 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 87 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : ¬ v 8 := u12x0 (d7863 v h) b101 b87 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b218 : v 218 := u6x4 h.g12.c1084 b8 b215 b216 b217 b219
  have b20 : v 20 := u10x2 (d7777 v h) b101 b8 b87 (neg2 b3) b216 b220 b215 (neg2 b17) b221
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d7865 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b313 : v 313 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g18.c1577 (neg2 b313) (neg2 b58)
  have b14 : v 14 := u3x2 h.g18.c1578 (neg2 b313) (neg2 b78)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d7866 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ ¬ v 329 ∨ ¬ v 581 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b26 : v 26 := u3x2 h.g38.c3413 (neg2 b610) (neg2 b329)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d7867 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 329 ∨ ¬ v 581 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b26 : v 26 := u3x2 h.g32.c2819 (neg2 b554) (neg2 b329)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b335 : ¬ v 335 := u3x1 h.g32.c2820 (neg2 b554) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d7868 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 28 ∨ v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b293 : ¬ v 293 := u3x1 h.g35.c3110 (neg2 b581) b28
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b554 : ¬ v 554 := u6x0 (d7867 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b553 : ¬ v 553 := u4x0 (d7855 v h) (neg2 b54) (neg2 b55) (neg2 b581)
  have b31 : ¬ v 31 := u7x0 (d7862 v h) (neg2 b54) (neg2 b476) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b609 : ¬ v 609 := u3x0 h.g38.c3410 (neg2 b311) b31
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d7869 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b401 : v 401 := u5x1 (d7844 v h) b54 (neg2 b581) (neg2 b62) (neg2 b171)
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b25 : v 25 := u3x2 h.g35.c3107 (neg2 b581) (neg2 b275)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d7871 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 281 ∨ v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b554 : ¬ v 554 := u6x0 (d7867 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b553 : ¬ v 553 := u4x0 (d7855 v h) (neg2 b54) (neg2 b55) (neg2 b581)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b28 : v 28 := u6x1 (d7868 v h) (neg2 b54) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b25) (neg2 b28)
  have b20 : ¬ v 20 := u4x1 h.g3.c311 (neg2 b17) (neg2 b25) (neg2 b28)
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b30 : ¬ v 30 := u7x0 (d7805 v h) b8 b20 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b31 : ¬ v 31 := u4x1 h.g5.c497 (neg2 b28) (neg2 b52) (neg2 b55)
  have b609 : ¬ v 609 := u3x0 h.g38.c3410 (neg2 b311) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b64 : ¬ v 64 := u3x1 h.g38.c3401 (neg2 b608) b30
  have b89 : v 89 := u2x1 h.g18.c1583 (neg2 b314)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  exact u4x4 (d4242 v h) (neg2 b89) b562 b559 b560

theorem d7872 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 562 ∨ ¬ v 101 ∨ ¬ v 28 ∨ v 610 ∨ v 478 ∨ ¬ v 311 ∨ v 313 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b609 : ¬ v 609 := u3x0 h.g38.c3410 (neg2 b311) b31
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b89 : v 89 := u2x1 h.g18.c1583 (neg2 b314)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b560 : v 560 := u4x3 (d4242 v h) (neg2 b89) b562 b559
  have b44 : v 44 := u3x2 h.g33.c2887 (neg2 b560) (neg2 b62)
  have b48 : v 48 := u3x2 h.g33.c2890 (neg2 b560) (neg2 b66)
  exact u4x4 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44) (neg2 b48)

theorem d7873 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b554 : ¬ v 554 := u6x0 (d7867 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b553 : ¬ v 553 := u4x0 (d7855 v h) (neg2 b54) (neg2 b55) (neg2 b581)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b28 : v 28 := u6x1 (d7868 v h) (neg2 b54) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b25 : ¬ v 25 := u6x0 (d7871 v h) b281 b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b31 : v 31 := u10x0 (d7872 v h) b562 (neg2 b101) (neg2 b28) b610 b478 (neg2 b311) b313 (neg2 b62) (neg2 b79)
  have b52 : ¬ v 52 := u4x2 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b55)
  have b476 : ¬ v 476 := u7x2 (d7862 v h) (neg2 b31) (neg2 b54) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b8 : v 8 := u6x1 (d7856 v h) b52 b393 (neg2 b581) (neg2 b62) (neg2 b171)
  exact u11x11 (d7797 v h) (neg2 b8) b476 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)

theorem d7874 (v : Nat → Prop) (h : Inputs v) : v 552 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : ¬ v 552 := fun z => rejected (Or.inl z)
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b553 : ¬ v 553 := u4x0 (d7855 v h) (neg2 b54) (neg2 b55) (neg2 b581)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b554 : ¬ v 554 := u6x0 (d7867 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b28 : v 28 := u6x1 (d7868 v h) (neg2 b54) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b281 : v 281 := u5x0 (d7873 v h) b552 (neg2 b581) (neg2 b62) (neg2 b171)
  have b26 : v 26 := u3x2 h.g35.c3108 (neg2 b581) (neg2 b281)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b20 : ¬ v 20 := u4x1 h.g3.c317 (neg2 b18) (neg2 b26) (neg2 b28)
  have b287 : ¬ v 287 := u3x1 h.g35.c3109 (neg2 b581) b27
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b31 : ¬ v 31 := u4x1 h.g5.c497 (neg2 b28) (neg2 b52) (neg2 b55)
  have b562 : ¬ v 562 := u5x0 (d7741 v h) (neg2 b323) (neg2 b6) (neg2 b335) (neg2 b3)
  exact u10x10 (d7872 v h) b31 b562 (neg2 b101) (neg2 b28) b610 b478 (neg2 b311) b313 (neg2 b62) (neg2 b79)

theorem d7875 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 101 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b552 : v 552 := u4x0 (d7874 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b609 : ¬ v 609 := u3x0 h.g38.c3410 (neg2 b311) b31
  have b562 : v 562 := u10x1 (d7872 v h) b31 (neg2 b101) (neg2 b28) b610 b478 (neg2 b311) b313 (neg2 b62) (neg2 b79)
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b353 : v 353 := u2x1 h.g33.c2900 (neg2 b562)
  have b42 : v 42 := u3x2 h.g33.c2902 (neg2 b562) (neg2 b329)
  have b30 : v 30 := u3x2 h.g38.c3401 (neg2 b608) (neg2 b64)
  have b281 : v 281 := u4x0 (d7765 v h) (neg2 b353) (neg2 b62) (neg2 b171)
  have b52 : ¬ v 52 := u4x2 h.g5.c496 (neg2 b28) (neg2 b30) (neg2 b54)
  have b26 : v 26 := u3x2 h.g35.c3108 (neg2 b581) (neg2 b281)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  exact u4x4 h.g5.c457 (neg2 b26) (neg2 b28) (neg2 b42) (neg2 b44)

theorem d7876 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b552 : v 552 := u4x0 (d7874 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b610 : ¬ v 610 := u6x0 (d7866 v h) (neg2 b329) (neg2 b581) (neg2 b2) (neg2 b5) (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b31 : v 31 := u5x0 (d7875 v h) (neg2 b101) (neg2 b581) (neg2 b62) (neg2 b171)
  have b52 : ¬ v 52 := u4x2 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b55)
  have b30 : ¬ v 30 := u4x0 h.g6.c502 (neg2 b31) (neg2 b54) (neg2 b55)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b608 : ¬ v 608 := u3x0 h.g38.c3401 (neg2 b64) b30
  have b32 : ¬ v 32 := u6x2 (d7753 v h) (neg2 b31) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  exact u2x2 h.g38.c3403 (neg2 b609) b317

theorem d7877 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 28 ∨ ¬ v 64 ∨ ¬ v 54 ∨ ¬ v 55 ∨ v 478 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b52 : ¬ v 52 := u4x2 h.g5.c497 (neg2 b28) (neg2 b31) (neg2 b55)
  have b30 : ¬ v 30 := u4x0 h.g6.c502 (neg2 b31) (neg2 b54) (neg2 b55)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b8 : ¬ v 8 := u11x0 (d7797 v h) b476 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u2x2 h.g25.c2225 (neg2 b425) (neg2 b293)

theorem d7878 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b478 : ¬ v 478 := u4x0 (d7748 v h) (neg2 b311) (neg2 b62) (neg2 b171)
  have b55 : v 55 := u7x0 (d7850 v h) (neg2 b311) b436 b404 (neg2 b5) (neg2 b6) (neg2 b381)
  have b54 : v 54 := u4x0 (d7869 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b552 : v 552 := u4x0 (d7874 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b101 : ¬ v 101 := u4x0 (d7876 v h) (neg2 b581) (neg2 b62) (neg2 b171)
  have b87 : v 87 := u12x1 (d7864 v h) b101 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b31 : ¬ v 31 := u14x0 (d7877 v h) (neg2 b28) (neg2 b64) (neg2 b54) (neg2 b55) b478 (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b314 : ¬ v 314 := u3x0 h.g18.c1587 (neg2 b87) b31
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b316 : v 316 := u5x3 (d4237 v h) b314 (neg2 b311) b312 b313
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b52 : ¬ v 52 := u4x2 h.g5.c496 (neg2 b28) (neg2 b30) (neg2 b54)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b46 : ¬ v 46 := u4x3 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44)
  have b616 : ¬ v 616 := u3x0 h.g39.c3483 (neg2 b64) b46
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  have b42 : v 42 := u3x2 h.g39.c3496 (neg2 b618) (neg2 b329)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g5.c457 (neg2 b28) (neg2 b42) (neg2 b44)
  have b335 : ¬ v 335 := u3x1 h.g39.c3497 (neg2 b618) b43
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  exact u4x4 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414) (neg2 b445)

theorem d7879 (v : Nat → Prop) (h : Inputs v) : ¬ v 618 ∨ ¬ v 329 ∨ v 46 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b618 : v 618 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b42 : v 42 := u3x2 h.g39.c3496 (neg2 b618) (neg2 b329)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b335 : ¬ v 335 := u3x1 h.g39.c3497 (neg2 b618) b43
  have b323 : ¬ v 323 := u3x1 h.g39.c3495 (neg2 b618) b41
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7880 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 87 ∨ ¬ v 329 ∨ v 580 ∨ ¬ v 44 ∨ ¬ v 28 ∨ v 581 ∨ ¬ v 2 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ v 210 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b26 : ¬ v 26 := u4x0 h.g5.c457 (neg2 b28) (neg2 b42) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b42) (neg2 b44)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  exact u11x11 (d6346 v h) b87 b221 b211 b213 b223 b20 b220 b210 (neg2 b18) b7 (neg2 b2)

theorem d7881 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 580 ∨ v 616 ∨ ¬ v 30 ∨ ¬ v 44 ∨ v 478 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44)
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b329 : v 329 := u7x0 (d7747 v h) (neg2 b311) (neg2 b5) (neg2 b136) (neg2 b6) (neg2 b68) (neg2 b79)
  have b618 : ¬ v 618 := u5x0 (d7879 v h) (neg2 b329) b46 (neg2 b62) (neg2 b171)
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b87 : ¬ v 87 := u3x1 h.g18.c1587 (neg2 b314) b31
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b42 : ¬ v 42 := u13x0 (d7880 v h) b87 (neg2 b329) b580 (neg2 b44) (neg2 b28) b581 (neg2 b2) b211 b220 (neg2 b18) b210 (neg2 b79)
  have b562 : ¬ v 562 := u3x0 h.g33.c2902 (neg2 b329) b42
  have b610 : v 610 := u10x4 (d7872 v h) b31 b562 (neg2 b101) (neg2 b28) b478 (neg2 b311) b313 (neg2 b62) (neg2 b79)
  have b26 : v 26 := u3x2 h.g38.c3413 (neg2 b610) (neg2 b329)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  exact u2x2 h.g27.c2375 (neg2 b466) b335

theorem d7882 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 310 ∨ v 286 ∨ ¬ v 329 ∨ v 333 ∨ v 307 ∨ v 52 ∨ ¬ v 28 ∨ v 49 ∨ v 283 ∨ v 331 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  have b275 : ¬ v 275 := u3x1 h.g40.c3528 (neg2 b621) b49
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b101 : ¬ v 101 := u3x1 h.g19.c1747 (neg2 b334) b26
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b87 : v 87 := u12x1 (d7864 v h) b101 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1361 (neg2 b284) (neg2 b87) b26

theorem d7883 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 333 ∨ v 616 ∨ v 588 ∨ v 46 ∨ v 307 ∨ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b618 : ¬ v 618 := u5x0 (d7879 v h) (neg2 b329) b46 (neg2 b62) (neg2 b171)
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b96 : v 96 := u21x0 (d7882 v h) b310 b286 (neg2 b329) b333 b307 b52 (neg2 b28) b49 b283 b331 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  have b42 : v 42 := u3x2 h.g36.c3199 (neg2 b590) (neg2 b329)
  have b335 : ¬ v 335 := u5x1 (d7803 v h) (neg2 b590) (neg2 b329) (neg2 b2) (neg2 b5)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b323 : ¬ v 323 := u3x1 h.g36.c3198 (neg2 b590) b41
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u5x5 h.g24.c2126 b11 b399 b400 b401 b402

theorem d7884 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 616 ∨ v 588 ∨ v 46 ∨ v 307 ∨ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : ¬ v 97 := fun z => rejected (Or.inl z)
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inl z))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b329 : ¬ v 329 := u10x0 (d7883 v h) b333 b616 b588 b46 b307 b52 (neg2 b28) (neg2 b62) (neg2 b171)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b323 : v 323 := u2x1 h.g24.c2123 (neg2 b402)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d7885 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 64 ∨ v 52 ∨ v 478 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b46 : ¬ v 46 := u4x3 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b44)
  have b588 : ¬ v 588 := u3x0 h.g36.c3186 (neg2 b64) b46
  have b616 : ¬ v 616 := u3x0 h.g39.c3483 (neg2 b64) b46
  have b97 : v 97 := u9x0 (d7884 v h) b616 b588 b46 b307 b52 (neg2 b28) (neg2 b62) (neg2 b171)
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  have b311 : v 311 := u2x1 h.g37.c3230 (neg2 b593)
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b580 : v 580 := u10x1 (d7881 v h) (neg2 b311) b616 (neg2 b30) (neg2 b44) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  exact u3x3 h.g28.c2432 (neg2 b476) (neg2 b65) b31

theorem d7886 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 426 ∨ v 478 ∨ ¬ v 28 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b8 : ¬ v 8 := u11x0 (d7797 v h) b476 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u2x2 h.g25.c2225 (neg2 b425) (neg2 b293)

theorem d7887 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 52 ∨ v 478 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b476 : v 476 := u12x0 (d7886 v h) b426 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b30 : ¬ v 30 := u8x0 (d7885 v h) (neg2 b64) b52 b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d7888 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 52 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 424 ∨ v 392 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d7889 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 476 ∨ ¬ v 44 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b172 : ¬ v 172 := u13x0 (d6351 v h) b221 b211 b289 b337 b443 b20 (neg2 b62) b19 (neg2 b18) b7 b27 (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b28)
  have b35 : v 35 := u14x7 (d6920 v h) b21 (neg2 b378) b172 (neg2 b62) b61 b19 (neg2 b18) b7 b20 (neg2 b10) b27 (neg2 b8) (neg2 b2)
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  exact u5x5 h.g29.c2586 b33 b511 b512 b513 b514

theorem d7890 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 560 ∨ v 552 ∨ v 588 ∨ v 580 ∨ v 52 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b553 : ¬ v 553 := u10x2 (d7816 v h) b52 b7 (neg2 b28) (neg2 b3) (neg2 b18) (neg2 b17) b424 b392 (neg2 b378)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b209 : v 209 := u12x1 (d7762 v h) b83 b357 b362 b364 b358 b553 b581 b552 b580 (neg2 b62) (neg2 b171)
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b45 : ¬ v 45 := u4x3 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b103 : ¬ v 103 := u3x1 h.g13.c1193 (neg2 b244) b45
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d7891 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ v 592 ∨ v 620 ∨ v 564 ∨ v 49 ∨ v 325 ∨ v 324 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d7892 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 27 ∨ v 26 ∨ v 43 ∨ ¬ v 281 ∨ v 560 ∨ v 552 ∨ v 588 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b445 : ¬ v 445 := u4x3 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b554 : ¬ v 554 := u3x0 h.g32.c2820 (neg2 b335) b27
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  exact u3x3 h.g15.c1375 (neg2 b286) (neg2 b101) b26

theorem d7893 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 478 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b241 : ¬ v 241 := u3x0 (d6838 v h) b205 b206
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b240 : ¬ v 240 := u2x1 h.g41.c3870 (neg2 b171)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b44 : v 44 := u7x0 (d7796 v h) b52 (neg2 b5) (neg2 b6) b424 b392 (neg2 b378)
  have b476 : v 476 := u12x0 (d7886 v h) b426 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b64 : ¬ v 64 := u7x0 (d7887 v h) b52 b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b8 : ¬ v 8 := u6x0 (d7889 v h) (neg2 b476) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b7 : v 7 := u9x0 (d7890 v h) b560 b552 b588 b580 b52 (neg2 b28) (neg2 b62) (neg2 b171)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x2 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b28)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b375 : ¬ v 375 := u10x0 (d7892 v h) b27 b26 b43 (neg2 b281) b560 b552 b588 (neg2 b62) (neg2 b171)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b323 : ¬ v 323 := u9x1 (d7891 v h) (neg2 b275) b592 b620 b564 b49 b325 b324 (neg2 b79)
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b209 : v 209 := u12x1 (d7762 v h) b83 b357 b362 b364 b358 b553 b581 b552 b580 (neg2 b62) (neg2 b171)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b29 : v 29 := u5x4 (d4948 v h) (neg2 b209) b242 b241 b240
  have b45 : ¬ v 45 := u4x3 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 h.g24.c2115 b9 b395 b396 b397 b398

theorem d7894 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ v 212 ∨ v 8 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b16 : ¬ v 16 := u15x0 (d7788 v h) b222 b212 b223 b213 (neg2 b3) (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) (neg2 b17) b210 b221
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d7895 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 580 ∨ v 284 ∨ v 212 ∨ v 26 ∨ v 8 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u16x0 (d7894 v h) b87 b212 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b281 : ¬ v 281 := u7x2 (d7778 v h) b26 (neg2 b101) (neg2 b94) b284 b283 b282
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  exact u4x4 (d7781 v h) b281 (neg2 b359) (neg2 b62) (neg2 b171)

theorem d7896 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 588 ∨ v 284 ∨ v 552 ∨ v 554 ∨ v 43 ∨ v 307 ∨ v 212 ∨ v 27 ∨ v 26 ∨ v 8 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b87 : v 87 := u8x0 (d7895 v h) b580 b284 b212 b26 b8 (neg2 b62) (neg2 b171)
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b338 : ¬ v 338 := u3x0 h.g20.c1778 (neg2 b87) b27
  have b305 : v 305 := u2x1 h.g32.c2809 (neg2 b553)
  have b311 : ¬ v 311 := u3x1 h.g32.c2815 (neg2 b553) b31
  have b287 : ¬ v 287 := u3x1 h.g32.c2812 (neg2 b553) b27
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b340 : v 340 := u6x5 h.g19.c1750 (neg2 b335) b336 b337 b338 b339
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b103 : ¬ v 103 := u3x1 h.g20.c1794 (neg2 b340) b43
  have b310 : v 310 := u5x1 (d4236 v h) (neg2 b305) b309 b306 b307
  exact u2x2 h.g17.c1552 (neg2 b310) b103

theorem d7897 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ v 284 ∨ v 564 ∨ v 552 ∨ v 554 ∨ v 212 ∨ v 26 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 78 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u16x0 (d7894 v h) b87 b212 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  exact u10x10 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 (neg2 b94) b330 b282 b4

theorem d7898 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 562 ∨ v 554 ∨ v 43 ∨ v 307 ∨ v 212 ∨ v 27 ∨ v 26 ∨ v 8 ∨ v 30 ∨ v 478 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b305 : v 305 := u18x0 (d7897 v h) b284 b564 b552 b554 b212 b26 b8 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b477 : ¬ v 477 := u3x0 h.g28.c2439 (neg2 b305) b30
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  exact u14x14 (d7896 v h) b65 b588 b284 b552 b554 b43 b307 b212 b27 b26 b8 b31 (neg2 b62) (neg2 b171)

theorem d7899 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 7 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b11 : ¬ v 11 := u4x1 h.g1.c160 (neg2 b7) (neg2 b52) (neg2 b54)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b27 : ¬ v 27 := u4x2 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b28)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b353 : ¬ v 353 := u2x1 h.g24.c2124 (neg2 b402)
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b64 : v 64 := u14x0 (d7898 v h) b562 b554 b43 b307 b212 b27 b26 b8 b30 b478 b31 (neg2 b62) (neg2 b171)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b498 : v 498 := u5x4 h.g28.c2504 b30 b495 b496 b497
  have b426 : v 426 := u12x1 (d7886 v h) b476 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b341 : v 341 := u2x1 h.g28.c2501 (neg2 b498)
  exact u2x2 h.g25.c2228 (neg2 b426) (neg2 b341)

theorem d7900 (v : Nat → Prop) (h : Inputs v) : ¬ v 618 ∨ ¬ v 335 ∨ ¬ v 329 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b618 : v 618 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u3x2 h.g39.c3496 (neg2 b618) (neg2 b329)
  have b43 : v 43 := u3x2 h.g39.c3497 (neg2 b618) (neg2 b335)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d7901 (v : Nat → Prop) (h : Inputs v) : v 562 ∨ v 553 ∨ v 618 ∨ v 590 ∨ v 44 ∨ v 212 ∨ v 26 ∨ v 8 ∨ v 30 ∨ v 478 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b562 : ¬ v 562 := fun z => rejected (Or.inl z)
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inl z))
  have b618 : ¬ v 618 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b293 : ¬ v 293 := u7x4 (d7806 v h) b44 b562 b618 b590 (neg2 b62) (neg2 b79)
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b87 : v 87 := u8x0 (d7895 v h) b580 b284 b212 b26 b8 (neg2 b62) (neg2 b171)
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d7902 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b11 : ¬ v 11 := u4x1 h.g1.c160 (neg2 b7) (neg2 b52) (neg2 b54)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b44 : ¬ v 44 := u8x0 (d7899 v h) (neg2 b7) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b562 : v 562 := u13x0 (d7901 v h) b553 b618 b590 b44 b212 b26 b8 b30 b478 b31 (neg2 b62) (neg2 b171)
  have b42 : v 42 := u3x2 h.g33.c2902 (neg2 b562) (neg2 b329)
  have b43 : v 43 := u3x2 h.g33.c2903 (neg2 b562) (neg2 b335)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d7903 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 323 ∨ v 457 ∨ v 425 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b562 : v 562 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b335 : ¬ v 335 := u5x3 (d7741 v h) (neg2 b562) (neg2 b323) (neg2 b6) (neg2 b3)
  have b41 : v 41 := u3x2 h.g33.c2901 (neg2 b562) (neg2 b323)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b329 : ¬ v 329 := u3x1 h.g33.c2902 (neg2 b562) b42
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  exact u5x5 h.g25.c2230 b8 b423 b424 b425 b426

theorem d7904 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ v 284 ∨ ¬ v 323 ∨ v 457 ∨ ¬ v 52 ∨ v 478 ∨ ¬ v 54 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b414 : ¬ v 414 := u4x2 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b445)
  have b25 : ¬ v 25 := u4x2 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b28)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b212 : v 212 := u18x5 (d7897 v h) b305 b284 b564 b552 b554 b26 b8 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d7905 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 564 ∨ v 552 ∨ v 554 ∨ v 310 ∨ v 309 ∨ v 8 ∨ v 284 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 28 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 78 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b212 : v 212 := u18x5 (d7897 v h) b305 b284 b564 b552 b554 b26 b8 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d7906 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 44 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b7 : ¬ v 7 := u7x0 (d7902 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b335 : v 335 := u10x0 (d7904 v h) b284 (neg2 b323) b457 (neg2 b52) b478 (neg2 b54) (neg2 b28) (neg2 b62) (neg2 b171)
  have b314 : ¬ v 314 := u2x0 h.g18.c1583 b89
  have b302 : ¬ v 302 := u2x0 h.g17.c1492 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b583 : ¬ v 583 := u2x0 h.g35.c3126 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b293 : ¬ v 293 := u7x4 (d7806 v h) b44 b562 b618 b590 (neg2 b62) (neg2 b79)
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b20 : ¬ v 20 := u21x0 (d7905 v h) b564 b552 b554 b310 b309 b8 b284 (neg2 b52) (neg2 b54) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b10 : v 10 := u17x13 (d5991 v h) b253 b20 (neg2 b62) (neg2 b17) (neg2 b136) b251 b211 b221 b223 b213 (neg2 b18) (neg2 b6) b7 (neg2 b5) (neg2 b3) (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b508 : v 508 := u13x10 (d5119 v h) b96 b103 b302 b290 b289 b300 b301 b21 b507 b443 b444 b288
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : ¬ v 29 := u4x1 h.g5.c495 (neg2 b28) (neg2 b52) (neg2 b53)
  exact u3x3 h.g27.c2430 (neg2 b476) (neg2 b63) b29

theorem d7907 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : v 371 := u1x0 (d7624 v h) 
  have b7 : ¬ v 7 := u7x0 (d7902 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b8 : v 8 := u8x0 (d7906 v h) b44 b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : ¬ v 172 := u13x0 (d6351 v h) b221 b211 b289 b337 b443 b20 (neg2 b62) b19 (neg2 b18) b7 b27 (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b53 : ¬ v 53 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52)
  have b35 : v 35 := u14x7 (d6920 v h) b21 (neg2 b378) b172 (neg2 b62) b61 b19 (neg2 b18) b7 b20 (neg2 b10) b27 (neg2 b8) (neg2 b2)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b510 : ¬ v 510 := u3x0 h.g29.c2569 (neg2 b323) b33
  have b275 : ¬ v 275 := u8x2 (d4101 v h) b33 (neg2 b379) (neg2 b371) b37 b510 (neg2 b323) b9
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d7908 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 44 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b476 : v 476 := u11x1 (d7797 v h) (neg2 b8) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  exact u6x6 (d7889 v h) (neg2 b8) (neg2 b476) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)

theorem d7909 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 10 ∨ v 564 ∨ v 592 ∨ ¬ v 476 ∨ ¬ v 44 ∨ v 262 ∨ v 263 ∨ ¬ v 28 ∨ v 49 ∨ v 349 ∨ ¬ v 3 ∨ v 260 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 348 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b29 : ¬ v 29 := u4x1 h.g5.c467 (neg2 b28) (neg2 b44) (neg2 b45)
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b350 : ¬ v 350 := u2x0 h.g21.c1864 b90
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b352 : v 352 := u6x5 h.g21.c1840 (neg2 b347) b348 b349 b350 b351
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b102 : ¬ v 102 := u3x1 h.g21.c1883 (neg2 b352) b37
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  exact u6x6 h.g14.c1250 b29 b260 b261 b262 b263 b264

theorem d7910 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 592 ∨ v 588 ∨ ¬ v 476 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 54 ∨ v 263 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b397 : ¬ v 397 := u18x0 (d7909 v h) (neg2 b10) b564 b592 (neg2 b476) (neg2 b44) b262 b263 (neg2 b28) b49 b349 (neg2 b3) b260 (neg2 b136) (neg2 b18) (neg2 b17) b348 (neg2 b79)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b29 : ¬ v 29 := u4x1 h.g5.c495 (neg2 b28) (neg2 b52) (neg2 b53)
  have b45 : ¬ v 45 := u4x1 h.g6.c579 (neg2 b44) (neg2 b52) (neg2 b53)
  have b12 : ¬ v 12 := u4x1 h.g3.c303 (neg2 b10) (neg2 b53) (neg2 b54)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b353 : ¬ v 353 := u2x1 h.g25.c2250 (neg2 b434)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b335 : v 335 := u2x1 h.g27.c2364 (neg2 b462)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b553 : ¬ v 553 := u3x0 h.g32.c2814 (neg2 b299) b29
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b302 : ¬ v 302 := u2x0 h.g17.c1492 b89
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b304 : v 304 := u6x5 h.g17.c1468 (neg2 b299) b300 b301 b302 b303
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  exact u3x3 h.g17.c1510 (neg2 b304) (neg2 b101) b29

theorem d7911 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ v 221 ∨ v 8 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ v 220 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 215 ∨ ¬ v 17 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b212 : v 212 := u16x2 (d7894 v h) b94 b87 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d7913 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 20 ∨ ¬ v 476 ∨ v 8 ∨ v 7 ∨ v 30 ∨ v 31 ∨ v 581 ∨ v 361 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b11 : ¬ v 11 := u17x4 (d7822 v h) b87 b8 b20 b7 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210 b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b309 : ¬ v 309 := u3x0 h.g17.c1549 (neg2 b94) b30
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  exact u2x2 h.g22.c1955 (neg2 b362) b90

theorem d7914 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 87 ∨ v 552 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b281 : v 281 := u4x0 (d7781 v h) (neg2 b359) (neg2 b62) (neg2 b171)
  have b554 : ¬ v 554 := u3x0 h.g32.c2823 (neg2 b359) b31
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b26 : v 26 := u3x2 h.g32.c2811 (neg2 b553) (neg2 b281)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b287 : ¬ v 287 := u3x1 h.g32.c2812 (neg2 b553) b27
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d7915 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 10 ∨ ¬ v 476 ∨ v 8 ∨ v 7 ∨ v 30 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b583 : ¬ v 583 := u2x0 h.g35.c3126 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b87 : v 87 := u19x0 (d7913 v h) b20 (neg2 b476) b8 b7 b30 b31 b581 b361 (neg2 b3) b216 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b582 : ¬ v 582 := u6x0 (d7914 v h) (neg2 b87) b552 b31 (neg2 b62) (neg2 b171)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b253 : v 253 := u17x0 (d5991 v h) b20 (neg2 b62) (neg2 b17) (neg2 b136) b251 b211 b221 b223 b213 (neg2 b18) (neg2 b6) b7 b10 (neg2 b5) (neg2 b3) (neg2 b2)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b101 : ¬ v 101 := u10x5 (d5699 v h) b31 b313 b361 (neg2 b476) (neg2 b95) (neg2 b87) b360 b312 b583
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7916 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 476 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b44 : v 44 := u7x0 (d7907 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b7 : ¬ v 7 := u7x0 (d7902 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b8 : ¬ v 8 := u5x0 (d7908 v h) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b10 : ¬ v 10 := u11x0 (d7910 v h) b592 b588 (neg2 b476) (neg2 b44) (neg2 b52) (neg2 b54) b263 (neg2 b28) (neg2 b62) (neg2 b171)
  have b20 : v 20 := u9x0 (d7915 v h) b10 (neg2 b476) b8 b7 b30 b31 (neg2 b62) (neg2 b171)
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  have b353 : ¬ v 353 := u2x1 h.g27.c2376 (neg2 b466)
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b311 : ¬ v 311 := u3x1 h.g32.c2815 (neg2 b553) b31
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b103 : ¬ v 103 := u3x1 h.g19.c1749 (neg2 b334) b42
  have b310 : v 310 := u21x4 (d7905 v h) (neg2 b20) b564 b552 b554 b309 b8 b284 (neg2 b52) (neg2 b54) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  exact u2x2 h.g17.c1552 (neg2 b310) b103

theorem d7917 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u7x0 (d7907 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b8 : ¬ v 8 := u5x0 (d7908 v h) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b7 : ¬ v 7 := u7x0 (d7902 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b10 : ¬ v 10 := u11x0 (d7910 v h) b592 b588 (neg2 b476) (neg2 b44) (neg2 b52) (neg2 b54) b263 (neg2 b28) (neg2 b62) (neg2 b171)
  have b20 : v 20 := u9x0 (d7915 v h) b10 (neg2 b476) b8 b7 b30 b31 (neg2 b62) (neg2 b171)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  have b353 : ¬ v 353 := u2x1 h.g27.c2376 (neg2 b466)
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b87 : ¬ v 87 := u8x0 (d7916 v h) (neg2 b476) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u8x8 (d7895 v h) b87 b580 b284 b212 b26 b8 (neg2 b62) (neg2 b171)

theorem d7918 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 284 ∨ ¬ v 335 ∨ v 564 ∨ v 552 ∨ v 305 ∨ v 8 ∨ v 30 ∨ v 355 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 78 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b357 : ¬ v 357 := u3x0 h.g21.c1921 (neg2 b94) b30
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b26 : v 26 := u18x6 (d7897 v h) b305 b284 b564 b552 b554 b212 b8 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  exact u6x6 h.g19.c1750 (neg2 b335) b336 b337 b338 b339 b340

theorem d7919 (v : Nat → Prop) (h : Inputs v) : v 478 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : ¬ v 478 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b30 : ¬ v 30 := u4x1 h.g5.c496 (neg2 b28) (neg2 b52) (neg2 b54)
  have b7 : ¬ v 7 := u7x0 (d7902 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b44 : v 44 := u7x0 (d7907 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : ¬ v 46 := u4x1 h.g6.c580 (neg2 b44) (neg2 b52) (neg2 b54)
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b8 : ¬ v 8 := u5x0 (d7908 v h) (neg2 b44) (neg2 b28) (neg2 b62) (neg2 b171)
  have b476 : ¬ v 476 := u7x0 (d7917 v h) b478 (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b426 : v 426 := u12x1 (d7886 v h) b476 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b496 : v 496 := u5x2 h.g28.c2504 b30 b495 b497 b498
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b64 : ¬ v 64 := u2x1 h.g28.c2497 (neg2 b496)
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b87 : v 87 := u19x0 (d7918 v h) b284 (neg2 b335) b564 b552 b305 b8 b30 b355 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b26 : v 26 := u3x2 h.g32.c2819 (neg2 b554) (neg2 b329)
  have b27 : v 27 := u3x2 h.g32.c2820 (neg2 b554) (neg2 b335)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7920 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 46 ∨ ¬ v 478 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d7921 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 478 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b26 : ¬ v 26 := u5x0 (d7920 v h) b46 (neg2 b478) (neg2 b62) (neg2 b171)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b466 : v 466 := u5x4 h.g27.c2378 b22 b463 b464 b465
  have b323 : v 323 := u2x1 h.g24.c2123 (neg2 b402)
  have b335 : v 335 := u2x1 h.g27.c2375 (neg2 b466)
  have b25 : v 25 := u3x2 h.g28.c2443 (neg2 b478) (neg2 b323)
  have b27 : v 27 := u3x2 h.g28.c2445 (neg2 b478) (neg2 b335)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d7922 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 46 ∨ v 593 ∨ ¬ v 341 ∨ ¬ v 54 ∨ v 49 ∨ ¬ v 136 ∨ ¬ v 68 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b52 : ¬ v 52 := u4x2 h.g6.c580 (neg2 b44) (neg2 b46) (neg2 b54)
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b344 : ¬ v 344 := u2x0 h.g20.c1819 b90
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  exact u6x6 h.g20.c1795 (neg2 b341) b342 b343 b344 b345 b346

theorem d7923 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b478 : v 478 := u6x0 (d7919 v h) (neg2 b54) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b311 : ¬ v 311 := u4x1 (d7748 v h) (neg2 b478) (neg2 b62) (neg2 b171)
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b46 : v 46 := u4x0 (d7921 v h) (neg2 b478) (neg2 b62) (neg2 b171)
  have b8 : v 8 := u10x0 (d7922 v h) (neg2 b46) b593 (neg2 b341) (neg2 b54) b49 (neg2 b136) (neg2 b68) (neg2 b62) (neg2 b79)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b36 : ¬ v 36 := u10x4 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u7x7 (d6437 v h) (neg2 b341) b36 b524 b373 (neg2 b378) b7 b9

theorem d7924 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 28 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 373 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 524 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b36 : ¬ v 36 := u10x4 (d6923 v h) (neg2 b18) (neg2 b6) b7 b20 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u7x7 (d6437 v h) (neg2 b341) b36 b524 b373 (neg2 b378) b7 b9

theorem d7925 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 290 ∨ v 552 ∨ v 554 ∨ v 8 ∨ ¬ v 478 ∨ ¬ v 3 ∨ v 216 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b553 : ¬ v 553 := u3x0 h.g32.c2812 (neg2 b287) b27
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  exact u6x6 h.g15.c1378 (neg2 b287) b288 b289 b290 b291 b292

theorem d7926 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 54 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b293 : ¬ v 293 := u5x2 (d7725 v h) (neg2 b341) (neg2 b2) b135 (neg2 b171)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b8 : ¬ v 8 := u12x0 (d7924 v h) (neg2 b341) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) b373 (neg2 b18) (neg2 b6) (neg2 b17) b524 (neg2 b378)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b353 : ¬ v 353 := u3x1 h.g28.c2447 (neg2 b478) b30
  have b496 : v 496 := u5x2 h.g28.c2504 b30 b495 b497 b498
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b64 : ¬ v 64 := u2x1 h.g28.c2497 (neg2 b496)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b27 : v 27 := u16x0 (d7925 v h) b290 b552 b554 b8 (neg2 b478) (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  exact u7x7 (d7778 v h) b26 (neg2 b101) (neg2 b281) (neg2 b94) b284 b283 b282

theorem d7927 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 8 ∨ ¬ v 52 ∨ v 478 ∨ ¬ v 46 ∨ v 31 ∨ ¬ v 28 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b476 : v 476 := u12x0 (d7886 v h) b426 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b344 : ¬ v 344 := u2x0 h.g20.c1819 b90
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b346 : v 346 := u6x5 h.g20.c1795 (neg2 b341) b342 b343 b344 b345
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b620 : v 620 := u4x3 (d4247 v h) (neg2 b104) b621 b619
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b56 : ¬ v 56 := u4x3 h.g6.c498 (neg2 b28) (neg2 b32) (neg2 b52)
  have b48 : ¬ v 48 := u4x3 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44)
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b442 : ¬ v 442 := u2x0 h.g26.c2273 b56
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d7928 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 28 ∨ v 440 ∨ v 408 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b56 : ¬ v 56 := u4x3 h.g6.c498 (neg2 b28) (neg2 b32) (neg2 b52)
  have b48 : ¬ v 48 := u4x3 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44)
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b442 : ¬ v 442 := u2x0 h.g26.c2273 b56
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d7929 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 32 ∨ v 64 ∨ v 8 ∨ v 478 ∨ v 31 ∨ v 49 ∨ v 367 ∨ v 361 ∨ v 355 ∨ v 289 ∨ v 337 ∨ ¬ v 136 ∨ ¬ v 68 ∨ v 366 ∨ v 360 ∨ v 354 ∨ v 336 ∨ v 288 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b362 : ¬ v 362 := u2x0 h.g22.c1955 b90
  have b368 : ¬ v 368 := u2x0 h.g22.c2001 b90
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  exact u6x6 h.g15.c1378 (neg2 b287) b288 b289 b290 b291 b292

theorem d7930 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 335 ∨ ¬ v 329 ∨ v 32 ∨ v 30 ∨ v 64 ∨ v 8 ∨ ¬ v 46 ∨ v 402 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b43 : ¬ v 43 := u13x0 (d7804 v h) b279 (neg2 b329) b616 b560 (neg2 b46) b402 b277 b400 (neg2 b2) (neg2 b5) b276 (neg2 b79)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b87 : v 87 := u19x0 (d7918 v h) b284 (neg2 b335) b564 b552 b305 b8 b30 b355 (neg2 b3) (neg2 b2) (neg2 b5) b211 (neg2 b78) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b353 : ¬ v 353 := u4x1 (d7765 v h) b281 (neg2 b62) (neg2 b171)
  exact u2x2 h.g32.c2817 (neg2 b554) b353

theorem d7931 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 338 ∨ v 332 ∨ v 621 ∨ ¬ v 293 ∨ ¬ v 335 ∨ ¬ v 329 ∨ v 560 ∨ ¬ v 46 ∨ v 402 ∨ v 49 ∨ v 337 ∨ v 331 ∨ v 277 ∨ v 400 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 336 ∨ v 330 ∨ v 295 ∨ v 294 ∨ v 276 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inl z))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b621 : ¬ v 621 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b333 : v 333 := u6x4 h.g19.c1705 (neg2 b329) b330 b331 b332 b334
  have b339 : v 339 := u6x4 h.g19.c1750 (neg2 b335) b336 b337 b338 b340
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b279 : ¬ v 279 := u3x0 h.g15.c1325 (neg2 b97) b49
  have b43 : ¬ v 43 := u13x0 (d7804 v h) b279 (neg2 b329) b616 b560 (neg2 b46) b402 b277 b400 (neg2 b2) (neg2 b5) b276 (neg2 b79)
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b96 : ¬ v 96 := u3x1 h.g20.c1787 (neg2 b339) b43
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d7932 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 335 ∨ ¬ v 329 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g32.c2819 (neg2 b554) (neg2 b329)
  have b27 : v 27 := u3x2 h.g32.c2820 (neg2 b554) (neg2 b335)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7933 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 64 ∨ v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b341 : ¬ v 341 := u16x0 (d7927 v h) b8 (neg2 b52) b478 (neg2 b46) b31 (neg2 b28) b49 (neg2 b5) (neg2 b136) (neg2 b18) (neg2 b6) (neg2 b68) (neg2 b17) (neg2 b62) (neg2 b79)
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b83 : ¬ v 83 := u3x0 (d7763 v h) (neg2 b62) (neg2 b171)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b32 : ¬ v 32 := u9x0 (d7928 v h) (neg2 b44) (neg2 b52) (neg2 b28) b440 b408 (neg2 b5) (neg2 b6) (neg2 b382)
  have b413 : ¬ v 413 := u20x0 (d7929 v h) b32 b64 b8 b478 b31 b49 b367 b361 b355 b289 b337 (neg2 b136) (neg2 b68) b366 b360 b354 b336 b288 (neg2 b79)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u4x3 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b414)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b476 : ¬ v 476 := u12x0 (d7930 v h) (neg2 b335) (neg2 b329) b32 b30 b64 b8 (neg2 b46) b402 b31 (neg2 b62) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b90 : ¬ v 90 := u4x1 (d4243 v h) b565 b563 b564
  have b332 : ¬ v 332 := u2x0 h.g19.c1729 b90
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b66 : v 66 := u23x0 (d7931 v h) b338 b332 b621 (neg2 b293) (neg2 b335) (neg2 b329) b560 (neg2 b46) b402 b49 b337 b331 b277 b400 (neg2 b2) (neg2 b5) b336 b330 b295 b294 b276 (neg2 b79)
  have b504 : ¬ v 504 := u2x0 h.g29.c2519 (neg2 b66)
  have b505 : v 505 := u5x3 h.g29.c2526 b32 b503 b504 b506
  have b48 : v 48 := u2x1 h.g29.c2522 (neg2 b505)
  have b56 : ¬ v 56 := u4x3 h.g6.c582 (neg2 b44) (neg2 b48) (neg2 b52)
  have b592 : ¬ v 592 := u3x0 h.g37.c3229 (neg2 b66) b56
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b340 : v 340 := u6x5 h.g19.c1750 (neg2 b335) b336 b337 b338 b339
  have b554 : ¬ v 554 := u5x0 (d7932 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b27 : v 27 := u3x2 h.g20.c1792 (neg2 b340) (neg2 b101)
  have b26 : v 26 := u3x2 h.g19.c1747 (neg2 b334) (neg2 b101)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7934 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 44 ∨ v 560 ∨ v 552 ∨ v 8 ∨ v 478 ∨ ¬ v 46 ∨ v 402 ∨ v 31 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b554 : ¬ v 554 := u5x0 (d7932 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b309 : ¬ v 309 := u2x0 h.g17.c1545 b96
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b43 : ¬ v 43 := u13x0 (d7804 v h) b279 (neg2 b329) b616 b560 (neg2 b46) b402 b277 b400 (neg2 b2) (neg2 b5) b276 (neg2 b79)
  have b82 : ¬ v 82 := u3x1 h.g10.c896 (neg2 b171) b43
  have b562 : ¬ v 562 := u3x0 h.g33.c2903 (neg2 b335) b43
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b293 : ¬ v 293 := u7x4 (d7806 v h) b44 b562 b618 b590 (neg2 b62) (neg2 b79)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b553 : ¬ v 553 := u2x0 h.g32.c2809 b305
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b359 : ¬ v 359 := u4x1 (d7781 v h) b281 (neg2 b62) (neg2 b171)
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d7935 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b551 : ¬ v 551 := u2x0 h.g32.c2788 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b44 : ¬ v 44 := u7x0 (d7933 v h) b64 b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : ¬ v 335 := u11x0 (d7934 v h) b44 b560 b552 b8 b478 (neg2 b46) b402 b31 (neg2 b62) (neg2 b171)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b414 : ¬ v 414 := u4x2 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b445)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b562 : ¬ v 562 := u6x0 (d7903 v h) (neg2 b323) b457 b425 (neg2 b62) (neg2 b171)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b284 : ¬ v 284 := u2x0 h.g15.c1357 b89
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u8x8 (d7895 v h) b87 b580 b284 b212 b26 b8 (neg2 b62) (neg2 b171)

theorem d7936 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b64 : v 64 := u6x0 (d7935 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b592 : ¬ v 592 := u3x0 h.g36.c3228 (neg2 b64) b54
  have b620 : ¬ v 620 := u3x0 h.g39.c3525 (neg2 b64) b54
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b414 : ¬ v 414 := u4x2 h.g41.c3716 (neg2 b136) (neg2 b171) (neg2 b445)
  have b375 : ¬ v 375 := u4x2 h.g40.c3596 (neg2 b68) (neg2 b171) (neg2 b445)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b30 : v 30 := u5x0 h.g28.c2504 b495 b496 b497 b498
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b20 : v 20 := u7x2 (d7805 v h) (neg2 b30) b8 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b44 : ¬ v 44 := u4x2 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b46)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b25 : ¬ v 25 := u4x2 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b28)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u3x1 h.g19.c1688 (neg2 b326) b25
  exact u15x15 (d7911 v h) b94 b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210

theorem d7937 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 94 ∨ v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u6x0 (d7935 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b20 : v 20 := u7x2 (d7805 v h) (neg2 b30) b8 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b44 : ¬ v 44 := u4x2 h.g5.c468 (neg2 b28) (neg2 b30) (neg2 b46)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b25 : ¬ v 25 := u4x2 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b28)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d7938 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 329 ∨ ¬ v 335 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b562 : v 562 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g33.c2903 (neg2 b562) (neg2 b335)
  have b42 : v 42 := u3x2 h.g33.c2902 (neg2 b562) (neg2 b329)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d7939 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b445 : ¬ v 445 := u6x0 (d7936 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b64 : v 64 := u6x0 (d7935 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b581 : ¬ v 581 := u3x0 (d7878 v h) (neg2 b62) (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b216 : ¬ v 216 := u2x0 h.g12.c1074 (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b101 : v 101 := u12x0 (d7864 v h) b87 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) b221
  have b94 : v 94 := u15x0 (d7911 v h) b87 b221 b8 (neg2 b3) b216 (neg2 b2) (neg2 b5) b211 b220 (neg2 b18) (neg2 b6) b215 (neg2 b17) b210
  have b476 : ¬ v 476 := u7x0 (d7937 v h) (neg2 b94) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b426 : v 426 := u12x1 (d7886 v h) b476 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b562 : ¬ v 562 := u5x0 (d7938 v h) (neg2 b329) (neg2 b335) (neg2 b2) (neg2 b5)
  have b44 : v 44 := u7x0 (d7806 v h) b562 b618 b590 (neg2 b293) (neg2 b62) (neg2 b79)
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b32 : ¬ v 32 := u9x0 (d7928 v h) (neg2 b44) (neg2 b52) (neg2 b28) b440 b408 (neg2 b5) (neg2 b6) (neg2 b382)
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  have b608 : ¬ v 608 := u3x0 h.g38.c3401 (neg2 b64) b30
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  exact u3x3 h.g38.c3418 (neg2 b610) (neg2 b359) b31

theorem d7940 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 87 ∨ ¬ v 335 ∨ v 592 ∨ v 620 ∨ ¬ v 64 ∨ ¬ v 52 ∨ v 478 ∨ ¬ v 46 ∨ v 31 ∨ ¬ v 28 ∨ v 331 ∨ v 440 ∨ ¬ v 3 ∨ v 408 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b30 : ¬ v 30 := u4x1 h.g5.c468 (neg2 b28) (neg2 b44) (neg2 b46)
  have b32 : ¬ v 32 := u9x0 (d7928 v h) (neg2 b44) (neg2 b52) (neg2 b28) b440 b408 (neg2 b5) (neg2 b6) (neg2 b382)
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b426 : v 426 := u12x1 (d7886 v h) b476 b478 (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  have b26 : v 26 := u3x2 h.g19.c1733 (neg2 b332) (neg2 b87)
  have b27 : v 27 := u3x2 h.g20.c1778 (neg2 b338) (neg2 b87)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d7941 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b46 : v 46 := u4x0 (d7775 v h) b54 (neg2 b62) (neg2 b171)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b464 : ¬ v 464 := u2x0 h.g27.c2370 b61
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b64 : v 64 := u6x0 (d7935 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b620 : ¬ v 620 := u3x0 h.g39.c3525 (neg2 b64) b54
  have b592 : ¬ v 592 := u3x0 h.g36.c3228 (neg2 b64) b54
  have b445 : ¬ v 445 := u6x0 (d7936 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b87 : v 87 := u6x0 (d7939 v h) b8 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b44 : ¬ v 44 := u22x0 (d7940 v h) (neg2 b87) (neg2 b335) b592 b620 (neg2 b64) (neg2 b52) b478 (neg2 b46) b31 (neg2 b28) b331 b440 (neg2 b3) b408 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b590 : ¬ v 590 := u5x0 (d7803 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b618 : ¬ v 618 := u5x0 (d7900 v h) (neg2 b335) (neg2 b329) (neg2 b2) (neg2 b5)
  have b562 : ¬ v 562 := u5x0 (d7938 v h) (neg2 b329) (neg2 b335) (neg2 b2) (neg2 b5)
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b293 : ¬ v 293 := u7x4 (d7806 v h) b44 b562 b618 b590 (neg2 b62) (neg2 b79)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b30 : v 30 := u5x0 h.g28.c2504 b495 b496 b497 b498
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b20 : v 20 := u7x2 (d7805 v h) (neg2 b30) b8 (neg2 b52) (neg2 b28) (neg2 b62) (neg2 b171)
  have b22 : ¬ v 22 := u4x1 h.g3.c328 (neg2 b20) (neg2 b28) (neg2 b30)
  exact u5x5 h.g27.c2378 b22 b463 b464 b465 b466

theorem d7942 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 28 ∨ ¬ v 62 ∨ ¬ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b511 : ¬ v 511 := u1x0 (d7628 v h) 
  have b49 : ¬ v 49 := u3x0 (d7854 v h) (neg2 b62) (neg2 b171)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b18 : v 18 := u3x2 (d4996 v h) (neg2 b171) b135
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : v 5 := u3x2 h.g10.c892 (neg2 b171) (neg2 b58)
  have b136 : v 136 := u3x1 (d5671 v h) (neg2 b171) b135
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b6 : v 6 := u3x2 (d5020 v h) (neg2 b171) b135
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b54 : ¬ v 54 := u5x0 (d7923 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b478 : ¬ v 478 := u5x0 (d7926 v h) b54 (neg2 b28) (neg2 b62) (neg2 b171)
  have b52 : v 52 := u6x0 (d7893 v h) b478 b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b8 : v 8 := u5x0 (d7941 v h) b31 (neg2 b28) (neg2 b62) (neg2 b171)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u6x1 (d6078 v h) (neg2 b18) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b476 : v 476 := u11x1 (d7797 v h) (neg2 b8) (neg2 b28) (neg2 b3) (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b6) (neg2 b17) (neg2 b62) (neg2 b79)
  have b27 : ¬ v 27 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b28)
  have b10 : v 10 := u7x1 (d6824 v h) (neg2 b18) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b172 : ¬ v 172 := u13x0 (d6351 v h) b221 b211 b289 b337 b443 b20 (neg2 b62) b19 (neg2 b18) b7 b27 (neg2 b2)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b28)
  have b53 : ¬ v 53 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52)
  have b35 : v 35 := u14x7 (d6920 v h) b21 (neg2 b378) b172 (neg2 b62) b61 b19 (neg2 b18) b7 b20 (neg2 b10) b27 (neg2 b8) (neg2 b2)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  exact u2x2 h.g29.c2581 (neg2 b513) (neg2 b275)

end Cached8101.AsymSevenEight
