import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup01

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8336 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 21 ∨ v 312 ∨ v 17 ∨ ¬ v 266 ∨ v 360 ∨ ¬ v 275 ∨ v 1 ∨ v 67 ∨ v 358 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b357 : ¬ v 357 := u2x0 (d8081 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  exact u4x4 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22) (neg2 b24)

theorem d8337 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 312 ∨ v 17 ∨ v 53 ∨ ¬ v 266 ∨ v 360 ∨ ¬ v 275 ∨ v 1 ∨ v 51 ∨ v 55 ∨ v 67 ∨ v 358 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u11x0 (d8336 v h) b21 b312 b17 (neg2 b266) b360 (neg2 b275) b1 b67 b358 b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u5x4 h.g19.c2634 b51 b53 b74 b55
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b66 : v 66 := u5x2 h.g12.c1329 b17 b21 b67 (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : v 115 := u4x2 (d8280 v h) b1 b116 (neg2 b66)
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d8338 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 1 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u7x0 (d8331 v h) b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b17 : ¬ v 17 := u8x0 (d8335 v h) b64 b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b21 : v 21 := u13x0 (d8337 v h) b312 b17 b53 (neg2 b266) b360 (neg2 b275) b1 b51 b55 b67 b358 b5
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b57 : v 57 := u9x1 (d8333 v h) b61 b64 b1 b235 (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u7x0 (d8272 v h) b235 b199 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b58 : ¬ v 58 := u7x0 (d8273 v h) b235 b199 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b62 : v 62 := u5x2 h.g21.c2898 b58 b61 b63 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8339 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 66 ∨ ¬ v 48 ∨ ¬ v 64 ∨ v 53 ∨ v 199 ∨ v 1 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b21 : v 21 := u5x1 h.g12.c1330 b17 b66 b67 b24
  have b57 : ¬ v 57 := u4x2 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b64)
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b74 : v 74 := u5x2 h.g20.c2636 b51 b53 b55 b56
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d8340 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 48 ∨ v 53 ∨ v 199 ∨ ¬ v 49 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8341 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 322 ∨ v 350 ∨ v 41 ∨ v 66 ∨ ¬ v 208 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6931 (neg2 b208) b45
  have b349 : ¬ v 349 := u3x0 h.g52.c7163 (neg2 b208) b45
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8342 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b357 : ¬ v 357 := u2x0 (d8081 v h) b1
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b53 : ¬ v 53 := u7x0 (d8331 v h) b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b64 : v 64 := u7x0 (d8338 v h) b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b43 : ¬ v 43 := u7x1 (d8221 v h) (neg2 b64) b235 b199 (neg2 b59) b127 (neg2 b19)
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b66 : ¬ v 66 := u6x0 (d8322 v h) b43 b1 (neg2 b163) b35 b5
  have b17 : v 17 := u15x0 (d8339 v h) b66 (neg2 b48) (neg2 b64) b53 b199 b1 (neg2 b49) (neg2 b225) b235 b51 b55 b67 (neg2 b59) (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b41 : ¬ v 41 := u10x0 (d8340 v h) (neg2 b17) (neg2 b48) b53 b199 (neg2 b49) b235 b51 b55 b127
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b61 : ¬ v 61 := u4x2 h.g8.c753 (neg2 b45) (neg2 b48) (neg2 b64)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d8343 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 64 ∨ ¬ v 248 ∨ v 11 ∨ v 22 ∨ v 9 ∨ v 24 ∨ v 245 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : v 219 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u3x1 h.g30.c3883 (neg2 b219) b24
  have b95 : ¬ v 95 := u3x1 h.g30.c3887 (neg2 b219) b64
  have b76 : v 76 := u5x4 h.g10.c939 b5 b9 b11 b75
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d8344 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 275 ∨ ¬ v 48 ∨ v 66 ∨ v 41 ∨ ¬ v 266 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 296 ∨ ¬ v 225 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  have b74 : v 74 := u5x2 h.g20.c2636 b51 b53 b55 b56
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b64 : ¬ v 64 := u4x3 h.g8.c753 (neg2 b45) (neg2 b48) (neg2 b61)
  have b244 : ¬ v 244 := u3x1 h.g49.c6856 (neg2 b312) b21
  have b297 : ¬ v 297 := u2x0 h.g48.c6727 b244
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b219 : ¬ v 219 := u9x0 (d8343 v h) b64 (neg2 b248) b11 b22 b9 b24 b245 b5
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d8345 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 21 ∨ v 88 ∨ v 15 ∨ ¬ v 275 ∨ v 43 ∨ v 350 ∨ v 348 ∨ v 85 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b92 : ¬ v 92 := u5x4 h.g20.c2653 b51 b53 b54 b55
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d8346 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 9 ∨ v 88 ∨ v 15 ∨ ¬ v 45 ∨ ¬ v 275 ∨ v 43 ∨ v 322 ∨ v 350 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 296 ∨ v 235 ∨ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b11 : ¬ v 11 := u18x0 (d8345 v h) b21 b88 b15 (neg2 b275) b43 b350 b348 b85 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b235 b51 b55 b5
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b13 : v 13 := u4x1 (d7897 v h) b11 b5 b15
  have b75 : v 75 := u5x3 h.g10.c941 b5 b9 b11 b15
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b63 : ¬ v 63 := u4x3 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61)
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b92 : v 92 := u2x1 h.g29.c3805 (neg2 b207)
  have b243 : ¬ v 243 := u3x0 h.g32.c4044 (neg2 b92) b53
  have b54 : v 54 := u5x2 h.g20.c2653 b51 b53 b55 (neg2 b92)
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b297 : ¬ v 297 := u2x0 h.g48.c6727 b244
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b247 : v 247 := u7x1 (d7834 v h) b11 b15 b176 b22 (neg2 b275) b5
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  exact u3x3 h.g30.c3862 (neg2 b215) (neg2 b96) b63

theorem d8347 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 89 ∨ ¬ v 360 ∨ v 24 ∨ v 179 ∨ v 15 ∨ ¬ v 275 ∨ v 177 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 352 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b360 : v 360 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b92 : ¬ v 92 := u5x4 h.g20.c2653 b51 b53 b54 b55
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b355 : v 355 := u7x5 (d7832 v h) b13 (neg2 b256) b15 b24 (neg2 b275) b5
  have b252 : ¬ v 252 := u3x1 h.g53.c7256 (neg2 b360) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b90 : ¬ v 90 := u3x1 h.g27.c3621 (neg2 b178) b55
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8348 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 88 ∨ v 15 ∨ ¬ v 45 ∨ ¬ v 275 ∨ v 43 ∨ v 66 ∨ v 322 ∨ v 350 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 352 ∨ v 296 ∨ v 235 ∨ v 324 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ v 358 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b61 : ¬ v 61 := u24x0 (d8346 v h) b9 b88 b15 (neg2 b45) (neg2 b275) b43 b322 b350 b348 b320 b85 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b296 b235 b51 b55 (neg2 b59) b5 (neg2 b19)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b244 : ¬ v 244 := u3x1 h.g53.c7254 (neg2 b360) b9
  have b297 : ¬ v 297 := u2x0 h.g48.c6727 b244
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b11 : ¬ v 11 := u18x0 (d8347 v h) b89 (neg2 b360) b24 b179 b15 (neg2 b275) b177 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b352 b235 b51 b55 b5
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : ¬ v 248 := u3x1 h.g53.c7255 (neg2 b360) b11
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b176 : v 176 := u4x1 h.g41.c5422 b140 b212 b248
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b174 : v 174 := u4x2 h.g27.c3606 (neg2 b176) b173 b175
  have b92 : ¬ v 92 := u5x4 h.g20.c2653 b51 b53 b54 b55
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  exact u3x3 h.g27.c3596 (neg2 b174) (neg2 b91) b54

theorem d8349 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 43 ∨ ¬ v 48 ∨ v 66 ∨ v 41 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 352 ∨ v 296 ∨ ¬ v 225 ∨ v 235 ∨ v 324 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ v 358 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b15 : ¬ v 15 := u18x0 (d8344 v h) (neg2 b275) (neg2 b48) b66 b41 (neg2 b266) b53 (neg2 b17) (neg2 b1) (neg2 b49) b296 (neg2 b225) b51 b55 b67 (neg2 b59) b5 (neg2 b19)
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b9 : v 9 := u28x0 (d8348 v h) b88 b15 (neg2 b45) (neg2 b275) b43 b66 b322 b350 b348 b320 b85 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b352 b296 b235 b324 b51 b55 b67 (neg2 b59) b358 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b11 : ¬ v 11 := u18x0 (d8345 v h) b21 b88 b15 (neg2 b275) b43 b350 b348 b85 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b235 b51 b55 b5
  have b13 : v 13 := u4x1 (d7897 v h) b11 b5 b15
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d8351 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 64 ∨ v 68 ∨ ¬ v 45 ∨ v 15 ∨ ¬ v 48 ∨ v 66 ∨ v 199 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 235 ∨ v 67 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b24 : v 24 := u5x0 h.g44.c6244 b127 (neg2 b184) b199 b235
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b40 : v 40 := u5x1 h.g44.c6144 b15 (neg2 b184) b56 b64
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b37 : ¬ v 37 := u4x0 h.g7.c641 (neg2 b40) (neg2 b45) (neg2 b48)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d8352 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 162 ∨ v 43 ∨ v 51 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b161 : ¬ v 161 := u3x0 h.g26.c3513 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d8353 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 219 ∨ ¬ v 47 ∨ v 323 ∨ ¬ v 13 ∨ v 15 ∨ v 275 ∨ ¬ v 48 ∨ v 66 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 235 ∨ v 324 ∨ v 67 ∨ ¬ v 59 ∨ v 358 ∨ v 274 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b9 : ¬ v 9 := u4x0 h.g1.c136 (neg2 b13) (neg2 b45) (neg2 b47)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b325 : ¬ v 325 := u3x0 h.g50.c6964 (neg2 b244) b53
  have b360 : ¬ v 360 := u3x0 h.g53.c7254 (neg2 b244) b9
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b24 : v 24 := u5x0 h.g44.c6244 b127 (neg2 b184) b199 b235
  have b64 : v 64 := u13x1 (d8351 v h) (neg2 b184) b68 (neg2 b45) b15 (neg2 b48) b66 b199 (neg2 b17) (neg2 b49) b235 b67 b127
  exact u4x4 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59) (neg2 b64)

theorem d8354 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 47 ∨ v 11 ∨ v 15 ∨ v 275 ∨ ¬ v 48 ∨ v 66 ∨ v 41 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 235 ∨ v 324 ∨ v 67 ∨ ¬ v 59 ∨ v 358 ∨ v 274 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b13 : v 13 := u4x1 (d7897 v h) b11 b5 b15
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b45 : ¬ v 45 := u21x0 (d8353 v h) b219 (neg2 b47) b323 (neg2 b13) b15 b275 (neg2 b48) b66 b199 b53 (neg2 b17) (neg2 b49) b235 b324 b67 (neg2 b59) b358 b274 b127 (neg2 b19)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b68 : v 68 := u5x4 h.g17.c2141 b41 b45 b66 b67
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g40.c5178 b9 b45 b53 b61
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b176 : ¬ v 176 := u5x2 h.g41.c5494 b11 b38 b54 b62
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d8355 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 15 ∨ v 43 ∨ ¬ v 48 ∨ v 66 ∨ v 41 ∨ v 199 ∨ v 53 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 225 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b275 : ¬ v 275 := u22x0 (d8349 v h) b43 (neg2 b48) b66 b41 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b352 b296 (neg2 b225) b235 b324 b51 b55 b67 (neg2 b59) b358 b5 (neg2 b19)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b13 : v 13 := u4x1 (d7897 v h) b11 b5 b15
  have b75 : v 75 := u4x0 (d7891 v h) b11 b5 b15
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b91 : v 91 := u21x0 (d8354 v h) (neg2 b47) b11 b15 b275 (neg2 b48) b66 b41 b199 b53 (neg2 b17) (neg2 b1) (neg2 b49) b235 b324 b67 (neg2 b59) b358 b274 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b161 : ¬ v 161 := u3x0 h.g26.c3513 (neg2 b91) b51
  have b162 : v 162 := u6x1 (d8352 v h) (neg2 b91) b43 b51 (neg2 b163) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b61 : v 61 := u8x4 (d8317 v h) (neg2 b106) b161 b43 b57 b67 (neg2 b163) b5
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b64 : ¬ v 64 := u4x3 h.g8.c753 (neg2 b45) (neg2 b48) (neg2 b61)
  have b219 : v 219 := u21x1 (d8353 v h) (neg2 b45) (neg2 b47) b323 (neg2 b13) b15 b275 (neg2 b48) b66 b199 b53 (neg2 b17) (neg2 b49) b235 b324 b67 (neg2 b59) b358 b274 b127 (neg2 b19)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b24 : v 24 := u3x2 h.g30.c3883 (neg2 b219) (neg2 b75)
  have b95 : ¬ v 95 := u3x1 h.g30.c3887 (neg2 b219) b64
  have b328 : ¬ v 328 := u3x0 h.g50.c6991 (neg2 b220) b64
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  exact u2x2 h.g50.c6976 (neg2 b327) b176

theorem d8361 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 56 ∨ v 199 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b53 : v 53 := u5x1 h.g20.c2645 b51 (neg2 b90) b55 b56
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  exact u7x7 (d8327 v h) (neg2 b50) (neg2 b17) (neg2 b53) b199 (neg2 b49) b235 b127

theorem d8363 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 53 ∨ ¬ v 24 ∨ v 199 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 225 ∨ v 235 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b41 : ¬ v 41 := u4x0 h.g8.c705 (neg2 b46) (neg2 b49) (neg2 b54)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b74 : v 74 := u5x2 h.g20.c2636 b51 b53 b55 b56
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b43 : ¬ v 43 := u7x1 (d8220 v h) (neg2 b61) b235 b199 (neg2 b59) b127 (neg2 b19)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b48 : ¬ v 48 := u19x3 (d8355 v h) b11 b15 b43 b66 b41 b199 b53 (neg2 b17) (neg2 b1) (neg2 b225) b235 b51 b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  exact u5x5 h.g44.c6180 b16 b122 b48 b56 b64

theorem d8364 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 90 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b50 : v 50 := u8x2 (d8329 v h) (neg2 b101) b90 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  exact u4x4 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49) (neg2 b50)

theorem d8365 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 199 ∨ ¬ v 17 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b90 : ¬ v 90 := u9x0 (d8361 v h) b56 b199 (neg2 b17) (neg2 b49) b235 b51 b55 b5
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b101 : ¬ v 101 := u9x0 (d8364 v h) b90 (neg2 b17) (neg2 b1) (neg2 b49) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b53 : v 53 := u15x1 (d8363 v h) (neg2 b102) (neg2 b24) b199 (neg2 b17) (neg2 b1) (neg2 b225) b235 b51 b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b54 : ¬ v 54 := u7x0 (d8192 v h) (neg2 b17) (neg2 b49) b199 b235 (neg2 b53) b127
  have b50 : ¬ v 50 := u7x0 (d8327 v h) (neg2 b17) (neg2 b53) b199 (neg2 b49) b235 b127
  have b89 : ¬ v 89 := u5x1 h.g19.c2627 b51 b54 b55 b56
  have b69 : v 69 := u5x1 h.g19.c2519 b50 b54 b55 b56
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8366 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 50 ∨ v 56 ∨ v 199 ∨ ¬ v 17 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b90 : ¬ v 90 := u9x0 (d8361 v h) b56 b199 (neg2 b17) (neg2 b49) b235 b51 b55 b5
  have b101 : ¬ v 101 := u9x0 (d8364 v h) b90 (neg2 b17) (neg2 b1) (neg2 b49) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b54 : ¬ v 54 := u7x0 (d8192 v h) (neg2 b17) (neg2 b49) b199 b235 (neg2 b53) b127
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b172 : ¬ v 172 := u5x2 h.g40.c5269 b21 b127 b199 b235
  have b73 : v 73 := u5x1 h.g19.c2600 b51 b54 b55 b56
  have b69 : v 69 := u5x1 h.g19.c2519 b50 b54 b55 b56
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b208 : ¬ v 208 := u9x4 (d8330 v h) b6 (neg2 b70) b50 b21 b51 (neg2 b163) b35 b105
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b18 : v 18 := u3x2 h.g47.c6621 (neg2 b284) (neg2 b230)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d8367 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 102 ∨ v 56 ∨ ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b74 : v 74 := u5x2 h.g20.c2636 b51 b53 b55 b56
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8368 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 199 ∨ ¬ v 17 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b90 : ¬ v 90 := u9x0 (d8361 v h) b56 b199 (neg2 b17) (neg2 b49) b235 b51 b55 b5
  have b101 : ¬ v 101 := u9x0 (d8364 v h) b90 (neg2 b17) (neg2 b1) (neg2 b49) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b53 : v 53 := u13x0 (d8367 v h) (neg2 b102) b56 (neg2 b17) (neg2 b1) (neg2 b49) b51 b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b50 : ¬ v 50 := u7x0 (d8327 v h) (neg2 b17) (neg2 b53) b199 (neg2 b49) b235 b127
  exact u10x10 (d8366 v h) (neg2 b53) b50 b56 b199 (neg2 b17) b55 (neg2 b163) b35 b5 (neg2 b19)

theorem d8370 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 70 ∨ v 41 ∨ v 199 ∨ v 57 ∨ ¬ v 17 ∨ ¬ v 225 ∨ v 235 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u5x0 h.g35.c4456 b127 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8371 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 379 ∨ v 41 ∨ v 199 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b101 : ¬ v 101 := u8x0 (d8329 v h) b90 b50 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : ¬ v 6 := u10x0 (d8370 v h) (neg2 b70) b41 b199 b57 (neg2 b17) (neg2 b225) b235 b127 (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b297 : ¬ v 297 := u3x0 h.g48.c6729 (neg2 b230) b50
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b89 : v 89 := u4x0 h.g19.c2411 b90 b91 b92
  exact u4x4 h.g48.c6735 (neg2 b89) b295 b296 b297

theorem d8372 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 17 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b24 : ¬ v 24 := u8x0 (d8365 v h) b199 (neg2 b17) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b56 : v 56 := u8x0 (d8368 v h) b199 (neg2 b17) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b41 : ¬ v 41 := u4x0 h.g8.c707 (neg2 b48) (neg2 b49) (neg2 b56)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b50 : v 50 := u10x0 (d8371 v h) b379 b41 b199 (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b42 : ¬ v 42 := u4x0 h.g8.c713 (neg2 b48) (neg2 b50) (neg2 b56)
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d8374 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 55 ∨ ¬ v 102 ∨ v 50 ∨ v 15 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b13 : v 13 := u4x1 (d7879 v h) b74 b5 b15
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u4x4 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42) (neg2 b47)

theorem d8375 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 17 ∨ ¬ v 225 ∨ ¬ v 163 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8377 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 102 ∨ v 50 ∨ v 15 ∨ ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b55 : v 55 := u9x1 (d8374 v h) b18 (neg2 b102) b50 b15 (neg2 b1) (neg2 b17) b235 b5
  have b13 : v 13 := u4x1 (d7879 v h) b74 b5 b15
  exact u4x4 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49) (neg2 b55)

theorem d8378 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 374 ∨ v 346 ∨ v 318 ∨ ¬ v 225 ∨ v 373 ∨ v 345 ∨ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8379 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : ¬ v 158 := u5x2 h.g35.c4437 b2 b34 b50 b58
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  exact u2x2 (d8055 v h) b261 b262

theorem d8380 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 15 ∨ ¬ v 199 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b18 : ¬ v 18 := u7x0 (d8379 v h) (neg2 b33) (neg2 b1) (neg2 b17) (neg2 b49) (neg2 b59) (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b101 : ¬ v 101 := u8x0 (d8329 v h) b90 b50 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : ¬ v 102 := u9x1 (d8377 v h) b18 b50 b15 (neg2 b1) (neg2 b17) (neg2 b49) b235 b5
  exact u2x2 (d7933 v h) b101 b102

theorem d8381 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 199 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b18 : ¬ v 18 := u7x0 (d8379 v h) (neg2 b33) (neg2 b1) (neg2 b17) (neg2 b49) (neg2 b59) (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : v 50 := u9x0 (d8380 v h) b15 (neg2 b199) (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b2 : ¬ v 2 := u4x1 h.g1.c141 (neg2 b1) (neg2 b49) (neg2 b50)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b13 : v 13 := u4x1 (d7879 v h) b74 b5 b15
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d8382 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 41 ∨ v 18 ∨ v 57 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  exact u4x4 (d7986 v h) b3 b41 b57 b194

theorem d8383 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b18 : ¬ v 18 := u7x0 (d8379 v h) (neg2 b33) (neg2 b1) (neg2 b17) (neg2 b49) (neg2 b59) (neg2 b19)
  have b15 : v 15 := u8x0 (d8381 v h) (neg2 b199) (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b48 : v 48 := u5x2 h.g44.c6313 b24 b40 b56 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b48)
  have b262 : ¬ v 262 := u9x0 (d8382 v h) b41 b18 b57 (neg2 b17) b235 (neg2 b163) b127 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  exact u5x5 h.g35.c4471 b18 b127 b42 b50 b235

theorem d8384 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : ¬ v 199 := u7x0 (d8383 v h) (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u7x2 (d8372 v h) b199 (neg2 b17) (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b41 : ¬ v 41 := u4x0 h.g8.c706 (neg2 b47) (neg2 b49) (neg2 b55)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b262 : ¬ v 262 := u9x0 (d8382 v h) b41 b18 b57 (neg2 b17) b235 (neg2 b163) b127 (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g8.c712 (neg2 b42) (neg2 b47) (neg2 b55)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b379 : v 379 := u10x1 (d8371 v h) b50 b41 b199 (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u3x3 h.g55.c7409 (neg2 b379) (neg2 b122) b50

theorem d8385 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b199 : ¬ v 199 := u7x0 (d8383 v h) (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u7x2 (d8372 v h) b199 (neg2 b17) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b41 : ¬ v 41 := u4x0 h.g8.c706 (neg2 b47) (neg2 b49) (neg2 b55)
  have b18 : v 18 := u7x0 (d8384 v h) (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b101 : ¬ v 101 := u8x0 (d8329 v h) b90 b50 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  have b379 : v 379 := u10x1 (d8371 v h) b50 b41 b199 (neg2 b17) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b122 : ¬ v 122 := u3x1 h.g55.c7409 (neg2 b379) b50
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b6 : ¬ v 6 := u10x0 (d8370 v h) (neg2 b70) b41 b199 b57 (neg2 b17) (neg2 b225) b235 b127 (neg2 b19)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d8386 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 221 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 51 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b75 : v 75 := u5x3 h.g19.c2594 b51 b73 b54 b56
  have b76 : v 76 := u4x0 (d7895 v h) b11 b5 b13
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d8387 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 196 ∨ ¬ v 199 ∨ v 57 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b15 : ¬ v 15 := u11x0 (d8386 v h) (neg2 b55) (neg2 b33) (neg2 b1) b221 b17 (neg2 b49) (neg2 b225) b51 b35 b5
  have b66 : ¬ v 66 := u4x0 (d7888 v h) b13 b5 b15
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b11 : v 11 := u5x2 h.g9.c893 b5 b73 b13 b15
  have b68 : v 68 := u8x0 (d8246 v h) b17 b57 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b56 : ¬ v 56 := u4x3 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u5x5 h.g19.c2597 b51 b73 b54 (neg2 b91) b56

theorem d8388 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 15 ∨ v 55 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 221 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 51 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b54 : v 54 := u5x2 h.g19.c2600 b51 b73 b55 b56
  have b74 : v 74 := u5x2 h.g19.c2582 b51 b73 b55 b56
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b38 : ¬ v 38 := u4x1 h.g7.c649 (neg2 b33) (neg2 b49) (neg2 b54)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b13 : v 13 := u4x1 (d7897 v h) b11 b5 b15
  have b75 : v 75 := u4x0 (d7891 v h) b11 b5 b15
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : v 76 := u5x4 h.g16.c1948 b35 b73 b38 b39
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  exact u3x3 h.g30.c3916 (neg2 b224) (neg2 b76) b17

theorem d8389 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 222 ∨ v 15 ∨ v 55 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 221 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 51 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b76 : v 76 := u5x4 h.g19.c2598 b51 b73 b54 b55
  have b75 : v 75 := u4x0 (d7891 v h) b11 b5 b15
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d8390 (v : Nat → Prop) (h : Inputs v) : v 222 ∨ v 15 ∨ v 55 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 221 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 51 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : ¬ v 222 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b56 : v 56 := u12x0 (d8388 v h) b15 b55 (neg2 b33) (neg2 b1) b221 b17 (neg2 b49) (neg2 b225) b51 b35 b5
  have b40 : ¬ v 40 := u4x1 h.g7.c651 (neg2 b33) (neg2 b49) (neg2 b56)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b38 : ¬ v 38 := u12x0 (d8389 v h) b222 b15 b55 (neg2 b33) (neg2 b1) b221 b17 (neg2 b49) (neg2 b225) b51 b5
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b11 : v 11 := u5x2 h.g9.c893 b5 b73 b13 b15
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d8391 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 58 ∨ v 17 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b74 : ¬ v 74 := u3x1 h.g30.c3900 (neg2 b222) b17
  have b102 : ¬ v 102 := u3x0 h.g22.c3109 (neg2 b94) b58
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d8392 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 221 ∨ v 222 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 51 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b15 : v 15 := u12x1 (d8390 v h) b222 b55 (neg2 b33) (neg2 b1) b221 b17 (neg2 b49) (neg2 b225) b51 b35 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b54 : v 54 := u5x2 h.g19.c2600 b51 b73 b55 b56
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b38 : ¬ v 38 := u4x1 h.g7.c649 (neg2 b33) (neg2 b49) (neg2 b54)
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : v 76 := u4x0 (d7895 v h) b11 b5 b13
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  exact u3x3 h.g30.c3916 (neg2 b224) (neg2 b76) b17

theorem d8393 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 57 ∨ ¬ v 158 ∨ v 58 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b55 : v 55 := u11x0 (d8392 v h) (neg2 b33) (neg2 b1) b221 b222 b17 (neg2 b49) (neg2 b225) b51 b35 b5
  have b196 : v 196 := u9x1 (d8387 v h) (neg2 b55) (neg2 b199) b57 b51 (neg2 b163) b35 b5 (neg2 b19)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b2 : ¬ v 2 := u4x1 h.g1.c141 (neg2 b1) (neg2 b49) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d8394 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 63 ∨ ¬ v 55 ∨ ¬ v 41 ∨ v 153 ∨ v 199 ∨ v 189 ∨ v 58 ∨ ¬ v 18 ∨ v 73 ∨ ¬ v 49 ∨ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b50 : ¬ v 50 := u4x2 h.g5.c460 (neg2 b18) (neg2 b23) (neg2 b55)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b39 : v 39 := u5x1 h.g42.c5804 b13 b153 b189 b63
  have b34 : ¬ v 34 := u4x2 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b39)
  have b2 : v 2 := u5x0 h.g34.c4428 b34 b153 b50 b58
  have b15 : ¬ v 15 := u8x0 (d8218 v h) (neg2 b2) (neg2 b18) (neg2 b41) (neg2 b1) b235 b199 b127
  have b11 : v 11 := u5x2 h.g9.c893 b5 b73 b13 b15
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8395 (v : Nat → Prop) (h : Inputs v) : v 216 ∨ v 1 ∨ v 338 ∨ v 57 ∨ v 355 ∨ v 222 ∨ v 17 ∨ ¬ v 225 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : ¬ v 216 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  exact u8x8 (d8246 v h) b68 b17 b57 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)

theorem d8396 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 199 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 262 ∨ ¬ v 18 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 235 ∨ v 67 ∨ ¬ v 59 ∨ v 274 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u5x2 h.g33.c4213 b17 b127 b199 (neg2 b225)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b1 : ¬ v 1 := u13x0 (d8394 v h) b63 (neg2 b55) (neg2 b41) b153 b199 b189 b58 (neg2 b18) b73 (neg2 b49) b235 b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b216 : v 216 := u12x0 (d8395 v h) b1 b338 b57 b355 b222 b17 (neg2 b225) b67 (neg2 b59) b5 (neg2 b19)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b122 : v 122 := u5x1 h.g43.c5852 b14 b47 (neg2 b216) b63
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d8397 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 1 ∨ v 55 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 6 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b122 : v 122 := u5x1 h.g43.c5855 b14 b47 b55 b63
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d8398 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 39 ∨ v 63 ∨ v 13 ∨ v 55 ∨ v 57 ∨ ¬ v 158 ∨ ¬ v 18 ∨ v 17 ∨ v 235 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b34) (neg2 b39)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b180 : ¬ v 180 := u5x2 h.g43.c5925 b23 b127 b55 b235
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b68 : v 68 := u8x0 (d8232 v h) b17 b57 b23 b63 b66 (neg2 b59) (neg2 b19)
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  exact u4x4 h.g30.c3863 (neg2 b216) b213 b214 b215

theorem d8399 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 13 ∨ ¬ v 1 ∨ ¬ v 41 ∨ v 199 ∨ ¬ v 18 ∨ v 73 ∨ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b15 : ¬ v 15 := u8x0 (d8218 v h) (neg2 b2) (neg2 b18) (neg2 b41) (neg2 b1) b235 b199 b127
  have b11 : v 11 := u5x2 h.g9.c893 b5 b73 b13 b15
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8400 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 2 ∨ v 13 ∨ v 55 ∨ v 153 ∨ v 57 ∨ ¬ v 158 ∨ ¬ v 18 ∨ v 17 ∨ v 235 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b39 : v 39 := u5x1 h.g43.c5810 b13 b153 b55 b63
  exact u13x13 (d8398 v h) b2 (neg2 b39) b63 b13 b55 b57 (neg2 b158) (neg2 b18) b17 b235 (neg2 b59) b5 (neg2 b19)

theorem d8401 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 214 ∨ v 180 ∨ v 250 ∨ v 13 ∨ v 249 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d8402 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 262 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b199 : ¬ v 199 := u9x0 (d8393 v h) b57 (neg2 b158) b58 b51 (neg2 b163) b35 b5 (neg2 b19)
  have b153 : ¬ v 153 := u5x2 h.g33.c4213 b17 b127 b199 (neg2 b225)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b55 : ¬ v 55 := u15x0 (d8396 v h) b199 b57 (neg2 b6) (neg2 b262) (neg2 b18) b17 (neg2 b49) (neg2 b225) b235 b67 (neg2 b59) b274 b5 (neg2 b19)
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b33 : ¬ v 33 := u11x1 (d8392 v h) b55 (neg2 b1) b221 b222 b17 (neg2 b49) (neg2 b225) b51 b35 b5
  have b13 : ¬ v 13 := u11x0 (d8397 v h) (neg2 b1) b55 (neg2 b41) b199 (neg2 b6) (neg2 b18) b235 (neg2 b59) b127 (neg2 b19)
  have b2 : ¬ v 2 := u9x0 (d8399 v h) b13 (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b63 : v 63 := u13x0 (d8400 v h) b2 b13 b55 b153 b57 (neg2 b158) (neg2 b18) b17 b235 (neg2 b59) b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b180 : ¬ v 180 := u5x2 h.g43.c5925 b23 b127 b55 b235
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d8403 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 33 ∨ v 66 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 17 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d8404 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 1 ∨ v 55 ∨ ¬ v 41 ∨ v 189 ∨ v 153 ∨ ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 158 ∨ ¬ v 18 ∨ v 17 ∨ v 235 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b63 : ¬ v 63 := u7x0 (d8272 v h) b235 b199 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b13 : ¬ v 13 := u11x0 (d8397 v h) (neg2 b1) b55 (neg2 b41) b199 (neg2 b6) (neg2 b18) b235 (neg2 b59) b127 (neg2 b19)
  have b39 : v 39 := u5x1 h.g43.c5810 b13 b153 b55 b63
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b2 : ¬ v 2 := u9x0 (d8399 v h) b13 (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b34) (neg2 b39)
  have b180 : ¬ v 180 := u5x2 h.g43.c5925 b23 b127 b55 b235
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b33 : ¬ v 33 := u4x0 h.g7.c622 (neg2 b39) (neg2 b41) (neg2 b47)
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b214 : v 214 := u6x1 (d8401 v h) (neg2 b68) b180 b250 b13 b249
  exact u3x3 h.g30.c3850 (neg2 b214) (neg2 b74) b23

theorem d8405 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 199 ∨ v 43 ∨ v 51 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b91 : ¬ v 91 := u6x0 (d8352 v h) b162 b43 b51 (neg2 b163) b5
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b160 : ¬ v 160 := u3x0 h.g26.c3505 (neg2 b90) b51
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d8406 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 262 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u8x0 (d8402 v h) (neg2 b262) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b199 : v 199 := u16x0 (d8404 v h) (neg2 b1) b55 (neg2 b41) b189 b153 (neg2 b57) (neg2 b6) (neg2 b158) (neg2 b18) b17 b235 b67 (neg2 b59) b5 (neg2 b19)
  have b68 : ¬ v 68 := u6x0 (d8405 v h) (neg2 b199) b43 b51 (neg2 b163) b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b22 : v 22 := u5x2 h.g12.c1346 b17 b21 b67 b68
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b64 : ¬ v 64 := u8x1 (d8314 v h) (neg2 b57) (neg2 b1) b21 b67 (neg2 b59) b5 (neg2 b19)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  exact u5x5 h.g51.c7058 (neg2 b71) b333 b334 b335 b336

theorem d8407 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 63 ∨ v 43 ∨ ¬ v 57 ∨ ¬ v 6 ∨ v 58 ∨ v 17 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  have b22 : v 22 := u5x2 h.g12.c1346 b17 b21 b67 b68
  have b1 : v 1 := u6x2 (d8322 v h) (neg2 b66) b43 (neg2 b163) b35 b5
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b64 : ¬ v 64 := u8x1 (d8314 v h) (neg2 b57) (neg2 b1) b21 b67 (neg2 b59) b5 (neg2 b19)
  exact u5x5 h.g20.c2844 b58 b69 b62 b63 b64

theorem d8408 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : v 57 := u8x0 (d8402 v h) (neg2 b262) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b55 : v 55 := u8x0 (d8406 v h) (neg2 b262) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b68 : v 68 := u11x0 (d8407 v h) b63 b43 (neg2 b57) (neg2 b6) b58 b17 (neg2 b163) b35 b5 (neg2 b19)
  have b199 : ¬ v 199 := u6x1 (d8405 v h) (neg2 b68) b43 b51 (neg2 b163) b5
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b1 : ¬ v 1 := u13x0 (d8394 v h) b63 (neg2 b55) (neg2 b41) b153 b199 b189 b58 (neg2 b18) b73 (neg2 b49) b235 b5
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b39 : v 39 := u5x1 h.g43.c5903 b14 b47 b194 b63
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b33 : ¬ v 33 := u4x0 h.g7.c650 (neg2 b39) (neg2 b49) (neg2 b55)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d8409 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 47 ∨ ¬ v 68 ∨ ¬ v 2 ∨ ¬ v 266 ∨ ¬ v 18 ∨ v 17 ∨ ¬ v 225 ∨ v 235 ∨ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b357 : ¬ v 357 := u2x0 (d8081 v h) b1
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u11x11 (d8336 v h) (neg2 b74) b21 b312 b17 (neg2 b266) b360 (neg2 b275) b1 b67 b358 b5

theorem d8410 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 68 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 266 ∨ ¬ v 18 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 235 ∨ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b1 : v 1 := u13x0 (d8409 v h) b47 (neg2 b68) (neg2 b2) (neg2 b266) (neg2 b18) b17 (neg2 b225) b235 b67 (neg2 b163) b35 b5
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d8411 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 41 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b262 : ¬ v 262 := u7x0 (d8408 v h) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b1 : v 1 := u6x0 (d8342 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : v 26 := u5x0 h.g36.c4581 (neg2 b122) b42 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d8412 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 55 ∨ ¬ v 41 ∨ v 272 ∨ ¬ v 122 ∨ v 58 ∨ ¬ v 18 ∨ v 73 ∨ ¬ v 49 ∨ v 235 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b199 : v 199 := u9x4 (d8399 v h) (neg2 b2) b13 (neg2 b1) (neg2 b41) (neg2 b18) b73 b235 b5
  have b26 : v 26 := u5x0 h.g36.c4581 (neg2 b122) b42 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d8413 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 208 ∨ v 304 ∨ v 301 ∨ v 68 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 17 ∨ v 67 ∨ v 302 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c374 (neg2 b18) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  exact u5x5 h.g48.c6793 (neg2 b66) b301 b302 b303 b304

theorem d8414 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 199 ∨ ¬ v 41 ∨ ¬ v 261 ∨ ¬ v 18 ∨ v 235 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b8 : v 8 := u3x2 h.g45.c6433 (neg2 b261) (neg2 b132)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d8415 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 132 ∨ v 50 ∨ ¬ v 208 ∨ v 304 ∨ v 301 ∨ v 68 ∨ ¬ v 2 ∨ v 272 ∨ v 58 ∨ ¬ v 18 ∨ v 17 ∨ v 67 ∨ v 302 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b29 : ¬ v 29 := u11x0 (d8413 v h) (neg2 b26) (neg2 b208) b304 b301 b68 (neg2 b2) (neg2 b18) b17 b67 b302
  exact u3x3 h.g45.c6516 (neg2 b271) (neg2 b208) b29

theorem d8416 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u7x0 (d8408 v h) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b55 : v 55 := u8x0 (d8411 v h) (neg2 b41) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b68 : ¬ v 68 := u14x1 (d8410 v h) (neg2 b55) (neg2 b41) (neg2 b2) (neg2 b266) (neg2 b18) b17 (neg2 b49) (neg2 b225) b235 b67 (neg2 b163) b35 b5
  have b1 : ¬ v 1 := u13x0 (d8412 v h) (neg2 b55) (neg2 b41) b272 (neg2 b122) b58 (neg2 b18) b73 (neg2 b49) b235 (neg2 b163) b5 (neg2 b19)
  have b301 : ¬ v 301 := u2x0 (d8067 v h) b1
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c460 (neg2 b18) (neg2 b23) (neg2 b55)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b39 : v 39 := u5x1 h.g42.c5804 b13 b153 b189 b63
  have b132 : ¬ v 132 := u7x0 (d8414 v h) b199 (neg2 b41) (neg2 b261) (neg2 b18) b235 b127
  have b168 : v 168 := u14x0 (d8415 v h) b132 b50 (neg2 b208) b304 b301 b68 (neg2 b2) b272 b58 (neg2 b18) b17 b67 b302
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x2 h.g5.c413 (neg2 b20) (neg2 b23) (neg2 b39)
  exact u5x5 h.g38.c4910 b7 b36 b153 b189 b60

theorem d8417 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 199 ∨ v 322 ∨ v 350 ∨ v 378 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8418 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b262 : ¬ v 262 := u7x0 (d8408 v h) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b41 : ¬ v 41 := u7x0 (d8416 v h) (neg2 b18) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b199 : v 199 := u4x2 (d8012 v h) (neg2 b225) b17 b41
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b43 : v 43 := u9x0 (d8417 v h) (neg2 b199) b322 b350 b378 b376 b348 b320 b85
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b26 : v 26 := u5x0 h.g36.c4581 (neg2 b122) b42 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d8419 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 41 ∨ v 18 ∨ v 17 ∨ ¬ v 49 ∨ ¬ v 225 ∨ v 235 ∨ v 67 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b199 : v 199 := u4x2 (d8012 v h) (neg2 b225) b17 b41
  have b43 : v 43 := u9x0 (d8417 v h) (neg2 b199) b322 b350 b378 b376 b348 b320 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b3 : v 3 := u4x1 (d7985 v h) (neg2 b225) b194 b41
  have b2 : ¬ v 2 := u4x1 h.g1.c141 (neg2 b1) (neg2 b49) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4439 b2 b34 b42 b189
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8420 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 58 ∨ ¬ v 33 ∨ v 189 ∨ v 18 ∨ ¬ v 49 ∨ v 235 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d8423 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 244 ∨ v 153 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 189 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c648 (neg2 b33) (neg2 b49) (neg2 b53)
  exact u5x5 h.g39.c5153 b9 b37 b153 b189 (neg2 b244)

theorem d8424 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u6x0 (d8418 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b199 : v 199 := u4x2 (d8012 v h) (neg2 b225) b17 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b43 : v 43 := u9x0 (d8417 v h) (neg2 b199) b322 b350 b378 b376 b348 b320 b85
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b42 : v 42 := u12x0 (d8419 v h) (neg2 b33) (neg2 b1) b41 b18 b17 (neg2 b49) (neg2 b225) b235 b67 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b59)
  have b2 : v 2 := u8x0 (d8420 v h) b58 (neg2 b33) b189 b18 (neg2 b49) b235 b127
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b53 : ¬ v 53 := u7x0 (d8423 v h) (neg2 b244) b153 (neg2 b33) (neg2 b1) b189 (neg2 b49)
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d8425 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 1 ∨ ¬ v 41 ∨ v 18 ∨ ¬ v 49 ∨ v 235 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  exact u5x5 h.g35.c4471 b18 b127 b42 b50 b235

theorem d8426 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 57 ∨ v 66 ∨ v 17 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d8427 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 33 ∨ v 189 ∨ ¬ v 41 ∨ v 18 ∨ v 17 ∨ ¬ v 49 ∨ v 235 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b58 : v 58 := u8x1 (d8420 v h) b2 (neg2 b33) b189 b18 (neg2 b49) b235 b127
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b57 : ¬ v 57 := u4x2 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b58)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b68 : v 68 := u7x0 (d8426 v h) b57 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d8430 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 68 ∨ ¬ v 208 ∨ ¬ v 42 ∨ v 304 ∨ v 199 ∨ v 301 ∨ ¬ v 2 ∨ v 17 ∨ v 235 ∨ v 67 ∨ v 302 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b303 : v 303 := u5x3 h.g48.c6793 (neg2 b66) b301 b302 b304
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  exact u3x3 h.g48.c6782 (neg2 b303) (neg2 b208) b9

theorem d8432 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 379 ∨ v 295 ∨ v 351 ∨ v 90 ∨ v 50 ∨ v 352 ∨ v 296 ∨ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b297 : ¬ v 297 := u3x0 h.g48.c6729 (neg2 b230) b50
  have b353 : ¬ v 353 := u3x0 h.g53.c7193 (neg2 b230) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8433 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 66 ∨ v 57 ∨ ¬ v 208 ∨ ¬ v 42 ∨ v 304 ∨ v 199 ∨ v 301 ∨ ¬ v 2 ∨ v 17 ∨ v 235 ∨ v 67 ∨ ¬ v 59 ∨ v 302 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b21 : v 21 := u13x0 (d8430 v h) b68 (neg2 b208) (neg2 b42) b304 b199 b301 (neg2 b2) b17 b235 b67 b302 b127
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d8434 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d8424 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b18 : ¬ v 18 := u6x0 (d8418 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b1 : ¬ v 1 := u7x1 (d8425 v h) (neg2 b2) (neg2 b41) b18 (neg2 b49) b235 b127
  have b301 : ¬ v 301 := u2x0 (d8067 v h) b1
  have b357 : ¬ v 357 := u2x0 (d8081 v h) b1
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u5x0 h.g37.c4760 b35 (neg2 b163) b51 b230
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b66 : ¬ v 66 := u6x0 (d8322 v h) b43 b1 (neg2 b163) b35 b5
  have b68 : v 68 := u16x0 (d8433 v h) b66 b57 (neg2 b208) (neg2 b42) b304 b199 b301 (neg2 b2) b17 b235 b67 (neg2 b59) b302 b127 (neg2 b19)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b24 : v 24 := u5x0 h.g44.c6253 b127 b48 b199 b235
  exact u4x4 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21) (neg2 b24)

theorem d8435 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b17 : ¬ v 17 := u6x0 (d8385 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b18 : ¬ v 18 := u6x0 (d8418 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b41 : v 41 := u6x0 (d8424 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b2 : ¬ v 2 := u6x0 (d8434 v h) b51 (neg2 b163) b35 b5 (neg2 b19)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  exact u12x12 (d8427 v h) b2 (neg2 b33) b189 (neg2 b41) b18 b17 (neg2 b49) b235 b67 (neg2 b59) b5 (neg2 b19)

theorem d8436 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 235 ∨ v 17 ∨ v 338 ∨ ¬ v 158 ∨ ¬ v 102 ∨ v 23 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d8437 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 380 ∨ v 90 ∨ v 327 ∨ v 383 ∨ ¬ v 262 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d8438 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 17 ∨ v 2 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u10x0 (d8436 v h) b235 b17 b338 (neg2 b158) (neg2 b102) b23 (neg2 b163) b35 b5
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b199 : ¬ v 199 := u12x0 (d8437 v h) b380 b90 b327 b383 (neg2 b262) (neg2 b55) (neg2 b51) (neg2 b59) (neg2 b163) b35 b5
  have b56 : ¬ v 56 := u7x0 (d8123 v h) (neg2 b55) b235 (neg2 b51) b199 b127 (neg2 b19)
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b49 : ¬ v 49 := u7x0 (d8121 v h) (neg2 b47) (neg2 b55) b235 (neg2 b51) b199 (neg2 b19)
  have b53 : v 53 := u5x1 h.g19.c2468 b49 b66 b67 b56
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b45 : ¬ v 45 := u4x0 h.g8.c724 (neg2 b47) (neg2 b53) (neg2 b55)
  exact u5x5 h.g40.c5280 b21 b127 b45 b199 b61

theorem d8439 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 2 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b235 : v 235 := u7x0 (d8438 v h) b17 b2 (neg2 b163) b35 b5 (neg2 b19)
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b235)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b43 : ¬ v 43 := u7x1 (d8225 v h) (neg2 b55) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b68 : v 68 := u11x0 (d8407 v h) b63 b43 (neg2 b57) (neg2 b6) b58 b17 (neg2 b163) b35 b5 (neg2 b19)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : ¬ v 87 := u3x1 h.g31.c3977 (neg2 b233) b43
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d8440 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 2 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b17 : v 17 := u6x0 (d8439 v h) b2 (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  exact u5x5 h.g36.c4673 b5 b35 (neg2 b163) b189 b225

theorem d8441 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b17 : v 17 := u6x0 (d8439 v h) b2 (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b18 : ¬ v 18 := u6x0 (d8440 v h) b2 (neg2 b163) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u7x7 (d8160 v h) (neg2 b17) (neg2 b6) (neg2 b19) b68 b67 (neg2 b53) (neg2 b51)

theorem d8442 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 102 ∨ ¬ v 158 ∨ ¬ v 2 ∨ v 23 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b76 : v 76 := u4x0 (d7877 v h) b74 b13 b5
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d8443 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 380 ∨ v 90 ∨ v 327 ∨ v 383 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  exact u12x12 (d8437 v h) (neg2 b199) b380 b90 b327 b383 (neg2 b262) (neg2 b55) (neg2 b51) (neg2 b59) (neg2 b163) b35 b5

theorem d8444 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 102 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b18 : v 18 := u10x0 (d8442 v h) (neg2 b102) (neg2 b158) (neg2 b2) b23 (neg2 b55) (neg2 b51) (neg2 b163) b35 b5
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b267 : ¬ v 267 := u11x0 (d8443 v h) b380 b90 b327 b383 (neg2 b55) (neg2 b51) (neg2 b59) (neg2 b163) b35 b5
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b189 : ¬ v 189 := u11x8 (d7815 v h) (neg2 b2) (neg2 b18) (neg2 b158) b58 (neg2 b33) b50 (neg2 b1) b272 (neg2 b163) (neg2 b19)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d8445 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 199 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c706 (neg2 b47) (neg2 b49) (neg2 b55)
  exact u5x5 h.g33.c4223 b17 b127 b41 b199 b57

theorem d8446 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 57 ∨ v 379 ∨ v 295 ∨ v 43 ∨ v 180 ∨ v 352 ∨ v 296 ∨ v 380 ∨ v 355 ∨ v 299 ∨ v 383 ∨ v 50 ∨ v 58 ∨ ¬ v 102 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : ¬ v 6 := u11x4 (d8407 v h) b68 b63 b43 (neg2 b57) b58 b17 (neg2 b163) b35 b5 (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : v 96 := u7x5 (d8138 v h) b58 (neg2 b122) (neg2 b194) b95 (neg2 b102) b299
  exact u5x5 (d8157 v h) b58 (neg2 b96) (neg2 b122) (neg2 b194) b383

theorem d8447 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 230 ∨ ¬ v 57 ∨ v 355 ∨ v 299 ∨ v 383 ∨ v 94 ∨ v 58 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b96 : ¬ v 96 := u5x1 (d8157 v h) b58 (neg2 b122) (neg2 b194) b383
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8448 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u10x0 (d8442 v h) (neg2 b102) (neg2 b158) (neg2 b2) b23 (neg2 b55) (neg2 b51) (neg2 b163) b35 b5
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b267 : ¬ v 267 := u11x0 (d8443 v h) b380 b90 b327 b383 (neg2 b55) (neg2 b51) (neg2 b59) (neg2 b163) b35 b5
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b199 : ¬ v 199 := u7x0 (d8444 v h) (neg2 b102) (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u7x1 (d8225 v h) (neg2 b55) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b49 : ¬ v 49 := u7x0 (d8445 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b13 : v 13 := u19x0 (d8446 v h) (neg2 b57) b379 b295 b43 b180 b352 b296 b380 b355 b299 b383 b50 b58 (neg2 b102) (neg2 b163) b35 b5 (neg2 b19)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b261 : ¬ v 261 := u11x0 (d8447 v h) b230 (neg2 b57) b355 b299 b383 b94 b58 (neg2 b59) (neg2 b163) b35
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b68 : v 68 := u11x0 (d8407 v h) b63 b43 (neg2 b57) (neg2 b6) b58 b17 (neg2 b163) b35 b5 (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b1 : ¬ v 1 := u4x0 h.g1.c118 (neg2 b13) (neg2 b41) (neg2 b47)
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d8449 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 327 ∨ v 299 ∨ v 383 ∨ v 355 ∨ v 58 ∨ v 6 ∨ ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b94 : v 94 := u11x6 (d8447 v h) (neg2 b261) b230 (neg2 b57) b355 b299 b383 b58 (neg2 b59) (neg2 b163) b35
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  exact u3x3 h.g50.c6986 (neg2 b328) (neg2 b194) b58

theorem d8450 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 158 ∨ v 23 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 265 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b230 : v 230 := u11x0 (d8449 v h) b327 b299 b383 b355 b58 b6 (neg2 b57) (neg2 b59) (neg2 b163) b35
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8451 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 50 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b102 : ¬ v 102 := u6x0 (d8448 v h) (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b57 : ¬ v 57 := u10x0 (d8450 v h) (neg2 b3) (neg2 b158) b23 (neg2 b51) (neg2 b59) (neg2 b163) b35 b265 (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b199 : v 199 := u7x1 (d8445 v h) (neg2 b49) (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b68 : v 68 := u8x0 (d8246 v h) b17 b57 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u5x2 h.g43.c5813 b13 b39 b189 b63
  exact u6x6 (d8401 v h) (neg2 b68) b214 b180 b250 b13 b249

theorem d8452 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 50 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b355 : v 355 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b58 : v 58 := u3x2 h.g53.c7210 (neg2 b355) (neg2 b158)
  have b199 : v 199 := u5x3 h.g43.c5921 b23 b127 (neg2 b180) b63
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d8453 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 50 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : ¬ v 199 := u5x3 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b235)
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d8454 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b102 : ¬ v 102 := u6x0 (d8448 v h) (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b57 : ¬ v 57 := u10x0 (d8450 v h) (neg2 b3) (neg2 b158) b23 (neg2 b51) (neg2 b59) (neg2 b163) b35 b265 (neg2 b19)
  have b189 : v 189 := u7x0 (d8451 v h) b50 (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b355 : ¬ v 355 := u7x0 (d8452 v h) b50 (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b18 : v 18 := u6x0 (d8453 v h) b50 (neg2 b158) (neg2 b163) b35 b5
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d8455 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b102 : ¬ v 102 := u6x0 (d8448 v h) (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b57 : ¬ v 57 := u10x0 (d8450 v h) (neg2 b3) (neg2 b158) b23 (neg2 b51) (neg2 b59) (neg2 b163) b35 b265 (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b50 : v 50 := u6x0 (d8454 v h) (neg2 b158) (neg2 b163) b35 b5 (neg2 b19)
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b68 : v 68 := u8x0 (d8246 v h) b17 b57 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  exact u6x6 (d8401 v h) (neg2 b68) b214 b180 b250 b13 b249

theorem d8456 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 13 ∨ v 180 ∨ v 23 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  exact u6x6 (d8401 v h) (neg2 b68) b214 b180 b250 b13 b249

theorem d8457 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 13 ∨ v 180 ∨ v 23 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3848 (neg2 b66) b13
  have b76 : v 76 := u4x0 (d7886 v h) (neg2 b66) b13 b5
  have b250 : ¬ v 250 := u3x0 h.g32.c4080 (neg2 b66) b13
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d8458 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 66 ∨ v 68 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u8x1 (d8232 v h) b68 b57 b23 b63 b66 (neg2 b59) (neg2 b19)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b53 : ¬ v 53 := u4x1 h.g9.c771 (neg2 b51) (neg2 b59) (neg2 b61)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d8459 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ ¬ v 19 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u9x0 (d8458 v h) b66 b68 b23 b63 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g5.c463 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d8460 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 180 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u5x0 (d8456 v h) b13 b180 b23 b5
  have b66 : ¬ v 66 := u5x0 (d8457 v h) b13 b180 b23 b5
  exact u8x8 (d8459 v h) b66 b68 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)

theorem d8462 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 213 ∨ v 73 ∨ v 6 ∨ v 214 ∨ ¬ v 66 ∨ ¬ v 13 ∨ ¬ v 3 ∨ v 23 ∨ v 63 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b47 : v 47 := u5x2 h.g43.c5933 b23 b127 (neg2 b216) b63
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b43 : ¬ v 43 := u4x0 h.g8.c717 (neg2 b47) (neg2 b51) (neg2 b55)
  have b76 : ¬ v 76 := u3x1 h.g30.c3858 (neg2 b215) b23
  have b1 : v 1 := u6x2 (d8322 v h) (neg2 b66) b43 (neg2 b163) b35 b5
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d8463 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 199 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  exact u4x4 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53) (neg2 b55)

theorem d8464 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 66 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u5x0 (d8455 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b13 : v 13 := u9x0 (d8460 v h) b180 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b216 : ¬ v 216 := u15x0 (d8462 v h) b213 b73 b6 b214 (neg2 b66) (neg2 b13) (neg2 b3) b23 b63 (neg2 b55) (neg2 b51) (neg2 b163) b35 b5
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b225 : ¬ v 225 := u3x1 h.g51.c7084 (neg2 b340) b17
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  have b199 : ¬ v 199 := u5x3 h.g36.c4676 b5 b35 (neg2 b163) b225
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b43 : ¬ v 43 := u7x1 (d8225 v h) (neg2 b55) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b76 : ¬ v 76 := u3x1 h.g28.c3684 (neg2 b188) b17
  have b1 : v 1 := u6x2 (d8322 v h) (neg2 b66) b43 (neg2 b163) b35 b5
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d8465 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 68 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b66 : v 66 := u8x0 (d8459 v h) b68 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)
  have b57 : ¬ v 57 := u6x0 (d8464 v h) (neg2 b66) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b43 : ¬ v 43 := u7x1 (d8225 v h) (neg2 b55) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b49 : ¬ v 49 := u7x0 (d8445 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b53 : ¬ v 53 := u7x0 (d8463 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b1 : v 1 := u6x2 (d8322 v h) (neg2 b66) b43 (neg2 b163) b35 b5
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b54 : v 54 := u5x2 h.g19.c2484 b49 b53 b67 b68
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u12x12 (d8283 v h) (neg2 b162) b62 b22 (neg2 b1) b57 (neg2 b2) (neg2 b70) (neg2 b75) b67 (neg2 b59) b5 (neg2 b19)

theorem d8466 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u5x0 (d8455 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b13 : v 13 := u9x0 (d8460 v h) b180 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u8x0 (d8459 v h) b68 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b199 : v 199 := u6x0 (d8465 v h) b68 (neg2 b163) b35 b5 (neg2 b19)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b216 : ¬ v 216 := u5x3 h.g43.c5888 b14 b39 b158 b63
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b291 : ¬ v 291 := u5x1 (d8239 v h) (neg2 b252) (neg2 b33) (neg2 b1) (neg2 b276)
  have b375 : ¬ v 375 := u3x0 h.g55.c7380 (neg2 b252) b39
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8467 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u5x0 (d8466 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u5x0 (d8455 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b13 : v 13 := u9x0 (d8460 v h) b180 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u5x0 (d8441 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b216 : ¬ v 216 := u5x3 h.g43.c5888 b14 b39 b158 b63
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b291 : ¬ v 291 := u5x1 (d8239 v h) (neg2 b252) (neg2 b33) (neg2 b1) (neg2 b276)
  have b375 : ¬ v 375 := u3x0 h.g55.c7380 (neg2 b252) b39
  have b319 : ¬ v 319 := u3x0 h.g50.c6915 (neg2 b252) b39
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b230 : ¬ v 230 := u3x1 h.g52.c7143 (neg2 b347) b34
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b6 : v 6 := u5x0 h.g37.c4757 b35 (neg2 b163) (neg2 b199) b230
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  exact u4x4 (d8019 v h) b41 b57 b49 b17

theorem d8468 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 199 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c728 (neg2 b47) (neg2 b55) (neg2 b56)
  exact u5x5 h.g44.c6255 b24 b127 b48 b199 b64

theorem d8469 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 (d8435 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u6x1 (d8325 v h) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b158 : ¬ v 158 := u5x0 (d8455 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b13 : v 13 := u9x0 (d8460 v h) b180 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b68 : v 68 := u5x0 (d8466 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b199 : ¬ v 199 := u5x0 (d8467 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u7x0 (d8445 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b53 : ¬ v 53 := u7x0 (d8463 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b56 : ¬ v 56 := u7x0 (d8468 v h) b199 (neg2 b55) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b54 : v 54 := u5x2 h.g19.c2486 b49 b53 b67 b56
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b11 : ¬ v 11 := u4x0 h.g2.c166 (neg2 b13) (neg2 b54) (neg2 b55)
  exact u5x5 (d8301 v h) b11 b22 b209 (neg2 b68) b5

theorem d8470 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 153 ∨ v 305 ∨ v 301 ∨ v 307 ∨ ¬ v 54 ∨ ¬ v 66 ∨ ¬ v 51 ∨ ¬ v 267 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b304 : ¬ v 304 := u3x0 h.g48.c6788 (neg2 b235) b5
  have b302 : v 302 := u5x2 h.g48.c6793 (neg2 b66) b301 b303 b304
  have b176 : v 176 := u2x1 h.g48.c6769 (neg2 b302)
  have b1 : v 1 := u3x2 h.g48.c6770 (neg2 b302) (neg2 b153)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x0 h.g3.c324 (neg2 b12) (neg2 b51) (neg2 b54)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8471 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 90 ∨ ¬ v 54 ∨ ¬ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b212 : ¬ v 212 := u5x3 h.g42.c5590 b22 b127 b163 b62
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b11 : ¬ v 11 := u4x0 h.g2.c166 (neg2 b13) (neg2 b54) (neg2 b55)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b43 : v 43 := u5x2 h.g36.c4685 b5 b35 (neg2 b199) b225
  have b235 : ¬ v 235 := u10x0 (d8470 v h) (neg2 b153) b305 b301 b307 (neg2 b54) (neg2 b66) (neg2 b51) (neg2 b267) b5
  have b21 : v 21 := u5x0 h.g40.c5266 b127 b163 b53 b235
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b64 : ¬ v 64 := u7x0 (d8176 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  exact u5x5 h.g21.c2898 b58 b61 b62 b63 b64

theorem d8472 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 53 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b66 : v 66 := u5x2 h.g19.c2468 b49 b53 b67 b56
  have b54 : v 54 := u5x2 h.g19.c2486 b49 b53 b67 b56
  have b90 : ¬ v 90 := u5x2 h.g19.c2477 b49 b53 b67 b56
  have b13 : ¬ v 13 := u12x0 (d8471 v h) b90 (neg2 b54) (neg2 b66) b53 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b180 : v 180 := u5x2 (d8457 v h) (neg2 b66) b13 b23 b5
  have b76 : v 76 := u4x0 (d7886 v h) (neg2 b66) b13 b5
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b179 : v 179 := u4x3 h.g27.c3631 (neg2 b180) b177 b178
  exact u3x3 h.g27.c3626 (neg2 b179) (neg2 b76) b23

theorem d8473 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 66 ∨ v 23 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b180 : v 180 := u5x2 (d8457 v h) (neg2 b66) b13 b23 b5
  have b76 : v 76 := u4x0 (d7886 v h) (neg2 b66) b13 b5
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b179 : v 179 := u4x3 h.g27.c3631 (neg2 b180) b177 b178
  exact u3x3 h.g27.c3626 (neg2 b179) (neg2 b76) b23

theorem d8474 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 54 ∨ v 53 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b90 : v 90 := u12x1 (d8471 v h) (neg2 b13) (neg2 b54) (neg2 b66) b53 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  exact u3x3 h.g22.c3108 (neg2 b102) (neg2 b90) b50

theorem d8475 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 53 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b66 : ¬ v 66 := u10x0 (d8474 v h) (neg2 b54) b53 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b68 : v 68 := u8x1 (d8459 v h) b66 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)
  have b11 : v 11 := u5x0 (d8301 v h) b22 b209 (neg2 b68) b5
  have b13 : ¬ v 13 := u4x1 h.g2.c166 (neg2 b11) (neg2 b54) (neg2 b55)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b180 : v 180 := u9x1 (d8460 v h) b13 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d8476 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 68 ∨ v 67 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b180 : v 180 := u9x1 (d8460 v h) b13 b23 b63 (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d8477 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 54 ∨ v 64 ∨ v 53 ∨ v 67 ∨ v 49 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u5x0 h.g33.c4209 b127 b163 b49 b235
  have b21 : v 21 := u5x0 h.g40.c5266 b127 b163 b53 b235
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  exact u5x5 h.g20.c2811 b57 b61 b62 b67 b64

theorem d8478 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b216 : ¬ v 216 := u5x3 h.g43.c5915 b23 b127 b163 b63
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b56 : v 56 := u10x0 (d8472 v h) b53 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  have b54 : ¬ v 54 := u10x0 (d8475 v h) b53 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b68 : v 68 := u5x4 h.g19.c2484 b49 b53 b54 b67
  have b13 : v 13 := u9x0 (d8476 v h) (neg2 b68) b67 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b15 : ¬ v 15 := u4x1 h.g2.c168 (neg2 b13) (neg2 b55) (neg2 b56)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b235 : v 235 := u10x0 (d8477 v h) b54 b64 b53 b67 b49 (neg2 b59) b163 b127 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b358 : v 358 := u5x2 h.g53.c7257 (neg2 b68) b357 b359 b360
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b184 : v 184 := u2x1 h.g53.c7233 (neg2 b358)
  have b1 : v 1 := u3x2 h.g53.c7234 (neg2 b358) (neg2 b153)
  have b2 : v 2 := u3x2 h.g53.c7235 (neg2 b358) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6544 (neg2 b184) b15
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b6 : ¬ v 6 := u4x0 h.g3.c326 (neg2 b16) (neg2 b51) (neg2 b56)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b71 : v 71 := u5x3 h.g19.c2565 b50 b53 b54 b72
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  exact u5x5 h.g51.c7058 (neg2 b71) b333 b334 b335 b336

theorem d8479 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 21 ∨ v 61 ∨ v 67 ∨ ¬ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b66 : v 66 := u8x0 (d8294 v h) b24 b64 b21 b61 b67 (neg2 b59) (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b15 : ¬ v 15 := u4x1 h.g2.c168 (neg2 b13) (neg2 b55) (neg2 b56)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  exact u6x6 (d8288 v h) b15 b255 b219 b183 b253 (neg2 b66)

theorem d8480 (v : Nat → Prop) (h : Inputs v) : v 255 ∨ v 219 ∨ v 90 ∨ v 380 ∨ ¬ v 66 ∨ v 15 ∨ v 56 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b255 : ¬ v 255 := fun z => rejected (Or.inl z)
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b254 : ¬ v 254 := u3x0 h.g33.c4105 (neg2 b66) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b183 : v 183 := u6x3 (d8288 v h) b15 b255 b219 b253 (neg2 b66)
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b91 : ¬ v 91 := u3x1 h.g27.c3654 (neg2 b183) b56
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8481 (v : Nat → Prop) (h : Inputs v) : v 219 ∨ v 48 ∨ ¬ v 3 ∨ v 90 ∨ v 50 ∨ v 115 ∨ ¬ v 2 ∨ ¬ v 70 ∨ ¬ v 66 ∨ v 15 ∨ v 292 ∨ v 64 ∨ v 56 ∨ v 293 ∨ v 49 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : ¬ v 219 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b182 : ¬ v 182 := u3x0 h.g27.c3641 (neg2 b66) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3873 (neg2 b66) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b255 : v 255 := u8x0 (d8480 v h) b219 b90 b380 (neg2 b66) b15 b56 b49
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b91 : ¬ v 91 := u3x1 h.g33.c4119 (neg2 b255) b56
  have b87 : ¬ v 87 := u3x1 h.g33.c4118 (neg2 b255) b48
  have b183 : ¬ v 183 := u3x0 h.g27.c3655 (neg2 b95) b64
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b1 : v 1 := u4x0 (d8280 v h) b116 b115 (neg2 b66)
  have b294 : ¬ v 294 := u3x0 h.g47.c6709 (neg2 b256) b48
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d8482 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 15 ∨ v 292 ∨ v 277 ∨ ¬ v 13 ∨ v 64 ∨ v 54 ∨ v 56 ∨ v 293 ∨ v 279 ∨ v 49 ∨ ¬ v 55 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b24 : v 24 := u5x0 h.g44.c6243 b127 b163 b56 b64
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b182 : ¬ v 182 := u3x0 h.g27.c3641 (neg2 b66) b15
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b43 : v 43 := u5x2 h.g36.c4685 b5 b35 (neg2 b199) b225
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b219 : v 219 := u16x0 (d8481 v h) b48 (neg2 b3) b90 b50 b115 (neg2 b2) (neg2 b70) (neg2 b66) b15 b292 b64 b56 b293 b49 (neg2 b158)
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  have b69 : v 69 := u5x1 h.g19.c2516 b50 b54 (neg2 b91) b56
  have b183 : ¬ v 183 := u3x0 h.g27.c3654 (neg2 b91) b56
  have b252 : v 252 := u2x1 h.g53.c7191 (neg2 b353)
  have b256 : ¬ v 256 := u3x1 h.g53.c7198 (neg2 b353) b56
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d8280 v h) b116 b115 (neg2 b66)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b280 : ¬ v 280 := u3x0 h.g46.c6592 (neg2 b252) b14
  exact u5x5 h.g46.c6594 (neg2 b69) b277 b278 b279 b280

theorem d8483 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 13 ∨ v 64 ∨ v 54 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b53 : v 53 := u9x0 (d8478 v h) b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b9 : ¬ v 9 := u4x0 h.g2.c164 (neg2 b13) (neg2 b53) (neg2 b55)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b56 : ¬ v 56 := u9x0 (d8479 v h) b21 b61 b67 (neg2 b51) (neg2 b55) (neg2 b59) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b66 : ¬ v 66 := u15x0 (d8482 v h) b15 b292 b277 (neg2 b13) b64 b54 b56 b293 b279 b49 (neg2 b55) b35 b5 (neg2 b19)
  have b68 : v 68 := u8x1 (d8459 v h) b66 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b358 : v 358 := u5x2 h.g53.c7257 (neg2 b68) b357 b359 b360
  have b184 : ¬ v 184 := u3x1 h.g46.c6544 (neg2 b274) b15
  exact u2x2 h.g53.c7233 (neg2 b358) b184

theorem d8484 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 64 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b53 : v 53 := u9x0 (d8478 v h) b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b56 : ¬ v 56 := u9x0 (d8479 v h) b21 b61 b67 (neg2 b51) (neg2 b55) (neg2 b59) b5 (neg2 b19)
  have b24 : v 24 := u5x0 h.g44.c6243 b127 b163 b56 b64
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  exact u5x5 h.g17.c2149 b41 b45 b66 b47 b48

theorem d8485 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 64 ∨ v 54 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : v 66 := u10x0 (d8484 v h) b64 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b53 : v 53 := u9x0 (d8478 v h) b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b56 : ¬ v 56 := u9x0 (d8479 v h) b21 b61 b67 (neg2 b51) (neg2 b55) (neg2 b59) b5 (neg2 b19)
  have b24 : v 24 := u5x0 h.g44.c6243 b127 b163 b56 b64
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b9 : ¬ v 9 := u4x0 h.g2.c164 (neg2 b13) (neg2 b53) (neg2 b55)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b15 : v 15 := u12x0 (d8483 v h) (neg2 b13) b64 b54 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b235 : v 235 := u5x4 h.g35.c4453 b18 b127 b163 b50
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b1 : v 1 := u3x2 h.g46.c6538 (neg2 b274) (neg2 b153)
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  exact u4x4 (d8001 v h) b49 b57 b163 b17

theorem d8486 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 54 ∨ v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b66 : v 66 := u10x0 (d8484 v h) b64 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u11x0 (d8485 v h) b64 b54 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  exact u4x4 (d8473 v h) b13 (neg2 b66) b23 b5

theorem d8487 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 67 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u4x1 (d8473 v h) b13 b23 b5
  have b68 : ¬ v 68 := u9x1 (d8476 v h) b13 b67 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  exact u8x8 (d8459 v h) b66 b68 (neg2 b19) b23 b63 (neg2 b51) b67 (neg2 b59)

theorem d8488 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 273 ∨ v 56 ∨ ¬ v 53 ∨ v 67 ∨ v 23 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b235 : v 235 := u5x4 h.g44.c6241 b24 b127 b163 b56
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b1 : v 1 := u3x2 h.g46.c6538 (neg2 b274) (neg2 b153)
  have b2 : v 2 := u3x2 h.g46.c6539 (neg2 b274) (neg2 b158)
  have b57 : ¬ v 57 := u8x0 (d8314 v h) (neg2 b64) (neg2 b1) b21 b67 (neg2 b59) b5 (neg2 b19)
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b46 : v 46 := u5x2 h.g17.c2161 b41 b45 b67 b48
  have b22 : v 22 := u5x2 h.g13.c1435 b18 b21 b23 b24
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d8489 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b53 : v 53 := u9x0 (d8478 v h) b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b56 : ¬ v 56 := u9x0 (d8479 v h) b21 b61 b67 (neg2 b51) (neg2 b55) (neg2 b59) b5 (neg2 b19)
  have b13 : v 13 := u8x0 (d8487 v h) b67 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b9 : ¬ v 9 := u4x0 h.g2.c164 (neg2 b13) (neg2 b53) (neg2 b55)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b64 : ¬ v 64 := u12x0 (d8488 v h) b273 b56 (neg2 b53) b67 b23 (neg2 b51) b49 (neg2 b59) b35 b5 (neg2 b19)
  have b54 : v 54 := u10x1 (d8486 v h) b64 b67 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b11 : ¬ v 11 := u4x0 h.g2.c166 (neg2 b13) (neg2 b54) (neg2 b55)
  have b57 : v 57 := u5x0 h.g20.c2817 b61 b62 b63 b64
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  exact u5x5 h.g12.c1346 b17 b21 b22 b67 b68

theorem d8492 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 64 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b67 : v 67 := u8x0 (d8489 v h) (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b61 : v 61 := u5x1 h.g20.c2799 b57 b66 b63 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c771 (neg2 b51) (neg2 b59) (neg2 b61)
  have b235 : v 235 := u5x4 h.g40.c5266 b21 b127 b163 b53
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b24 : ¬ v 24 := u4x1 h.g5.c438 (neg2 b19) (neg2 b43) (neg2 b48)
  have b56 : ¬ v 56 := u4x3 h.g8.c718 (neg2 b43) (neg2 b48) (neg2 b51)
  exact u5x5 h.g44.c6243 b24 b127 b163 b56 b64

theorem d8493 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 41 ∨ v 47 ∨ ¬ v 43 ∨ v 17 ∨ v 66 ∨ v 23 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b24 : v 24 := u5x4 h.g12.c1336 b17 b21 b66 b23
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  exact u4x4 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43) (neg2 b48)

theorem d8494 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b67 : v 67 := u8x0 (d8489 v h) (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b57 : v 57 := u9x0 (d8492 v h) b64 (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b61 : ¬ v 61 := u9x0 (d8493 v h) b41 b47 (neg2 b43) b17 b66 b23 (neg2 b59) (neg2 b19)
  have b58 : v 58 := u5x0 h.g20.c2880 b61 b70 b63 b64
  have b1 : ¬ v 1 := u4x0 h.g2.c169 (neg2 b2) (neg2 b57) (neg2 b58)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6538 (neg2 b153) b1
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d8495 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 48 ∨ v 47 ∨ ¬ v 43 ∨ v 24 ∨ v 66 ∨ ¬ v 74 ∨ v 23 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b21 : v 21 := u5x1 h.g12.c1345 b17 (neg2 b74) b23 b24
  have b45 : v 45 := u5x1 h.g17.c2149 b41 b66 b47 b48
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8496 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b216 : ¬ v 216 := u5x3 h.g43.c5915 b23 b127 b163 b63
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b67 : v 67 := u8x0 (d8489 v h) (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b64 : v 64 := u8x0 (d8494 v h) (neg2 b51) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b56 : ¬ v 56 := u4x1 h.g9.c774 (neg2 b51) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b235 : v 235 := u5x4 h.g44.c6241 b24 b127 b163 b56
  have b256 : ¬ v 256 := u5x4 h.g44.c6242 b24 b127 b163 b56
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  have b248 : v 248 := u2x1 h.g50.c6959 (neg2 b325)
  have b57 : ¬ v 57 := u10x0 (d8495 v h) b48 b47 (neg2 b43) b24 b66 (neg2 b74) b23 (neg2 b59) (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d8497 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8498 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 90 ∨ v 27 ∨ v 6 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ v 89 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b79 : ¬ v 79 := u3x1 h.g28.c3743 (neg2 b197) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d8499 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 92 ∨ v 41 ∨ v 6 ∨ ¬ v 153 ∨ v 51 ∨ v 49 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3455 (neg2 b92) b49
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b151 : ¬ v 151 := u3x0 h.g25.c3447 (neg2 b91) b49
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b150 : v 150 := u5x2 h.g25.c3457 (neg2 b153) b149 b151 b152
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : v 86 := u2x1 h.g25.c3433 (neg2 b150)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b101 : v 101 := u2x0 (d7933 v h) b102
  exact u2x2 (d8145 v h) (neg2 b101) (neg2 b113)

theorem d8500 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 96 ∨ v 152 ∨ v 41 ∨ ¬ v 153 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b150 : ¬ v 150 := u3x0 h.g25.c3440 (neg2 b94) b57
  exact u5x5 h.g25.c3457 (neg2 b153) b149 b150 b151 b152

theorem d8501 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 71 ∨ v 67 ∨ ¬ v 102 ∨ v 96 ∨ v 72 ∨ v 68 ∨ v 41 ∨ ¬ v 43 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b86 : v 86 := u2x1 h.g25.c3433 (neg2 b150)
  have b94 : ¬ v 94 := u3x1 h.g25.c3440 (neg2 b150) b57
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b61 : ¬ v 61 := u4x3 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59)
  have b18 : ¬ v 18 := u4x0 h.g5.c428 (neg2 b19) (neg2 b42) (neg2 b43)
  have b58 : ¬ v 58 := u4x2 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b59)
  have b62 : v 62 := u5x2 h.g21.c2893 b58 b61 (neg2 b95) b72
  have b22 : v 22 := u5x2 h.g12.c1427 b18 b21 b71 b72
  exact u4x4 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59) (neg2 b62)

theorem d8502 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 96 ∨ v 72 ∨ v 68 ∨ ¬ v 256 ∨ v 152 ∨ v 41 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 153 ∨ v 57 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b101 : ¬ v 101 := u2x0 (d8145 v h) (neg2 b113)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b150 : ¬ v 150 := u12x0 (d8501 v h) b71 b67 (neg2 b102) b96 b72 b68 b41 (neg2 b43) b57 (neg2 b59) (neg2 b19)
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b95 : ¬ v 95 := u3x1 h.g25.c3448 (neg2 b151) b57
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b254 : v 254 := u4x2 h.g33.c4120 (neg2 b256) b253 b255
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b16 : v 16 := u3x2 h.g33.c4106 (neg2 b254) (neg2 b70)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  exact u3x3 h.g33.c4105 (neg2 b254) (neg2 b66) b15

theorem d8503 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 43 ∨ ¬ v 153 ∨ v 57 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b25 : v 25 := u4x0 (d8037 v h) b57 b49 (neg2 b153)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b92 : v 92 := u12x0 (d8498 v h) b90 b27 b6 (neg2 b25) (neg2 b3) (neg2 b17) b235 b51 b89 b163 b5
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b152 : ¬ v 152 := u3x0 h.g25.c3455 (neg2 b92) b49
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b91 : ¬ v 91 := u8x0 (d8499 v h) (neg2 b92) b41 b6 (neg2 b153) b51 b49 b105
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b115 : ¬ v 115 := u6x0 (d8500 v h) b96 b152 b41 (neg2 b153) b57
  have b113 : ¬ v 113 := u15x0 (d8502 v h) b96 b72 b68 (neg2 b256) b152 b41 (neg2 b43) b6 (neg2 b3) (neg2 b153) b57 (neg2 b59) b5 (neg2 b19)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  have b86 : ¬ v 86 := u3x1 h.g23.c3206 (neg2 b114) b41
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b151 : ¬ v 151 := u3x0 h.g25.c3448 (neg2 b95) b57
  exact u5x5 h.g25.c3457 (neg2 b153) b149 b150 b151 b152

theorem d8504 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 57 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4688 b5 b35 b51 b225
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b90 : v 90 := u11x0 (d8503 v h) (neg2 b43) (neg2 b153) b57 b235 b51 b49 (neg2 b59) b163 b5 (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  have b150 : ¬ v 150 := u3x0 h.g25.c3439 (neg2 b90) b49
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b152 : ¬ v 152 := u3x0 h.g25.c3455 (neg2 b92) b49
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b96 : v 96 := u15x1 (d8502 v h) (neg2 b113) b72 b68 (neg2 b256) b152 b41 (neg2 b43) b6 (neg2 b3) (neg2 b153) b57 (neg2 b59) b5 (neg2 b19)
  have b95 : ¬ v 95 := u3x1 h.g25.c3448 (neg2 b151) b57
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b254 : v 254 := u4x2 h.g33.c4120 (neg2 b256) b253 b255
  have b24 : v 24 := u5x0 h.g44.c6238 b127 b163 (neg2 b220) b235
  have b16 : v 16 := u3x2 h.g33.c4106 (neg2 b254) (neg2 b70)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d8507 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 224 ∨ v 27 ∨ v 6 ∨ ¬ v 25 ∨ v 41 ∨ ¬ v 225 ∨ v 221 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ v 49 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b3 : v 3 := u4x1 (d7991 v h) (neg2 b225) b49 b41
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b90 : v 90 := u12x1 (d8498 v h) b92 b27 b6 (neg2 b25) (neg2 b3) (neg2 b17) b235 b51 b89 b163 b5
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b222 : ¬ v 222 := u3x0 h.g30.c3904 (neg2 b90) b49
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b176 : v 176 := u2x1 h.g50.c6951 (neg2 b324)
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b174 : v 174 := u4x2 h.g27.c3606 (neg2 b176) b173 b175
  exact u2x2 h.g27.c3590 (neg2 b174) b87

theorem d8508 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 224 ∨ v 6 ∨ v 41 ∨ ¬ v 225 ∨ v 221 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 55 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b3 : v 3 := u4x1 (d7991 v h) (neg2 b225) b49 b41
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b222 : ¬ v 222 := u3x0 h.g30.c3904 (neg2 b90) b49
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b176 : v 176 := u2x1 h.g50.c6951 (neg2 b324)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b175 : v 175 := u4x3 h.g27.c3606 (neg2 b176) b173 b174
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b76 : ¬ v 76 := u3x1 h.g27.c3601 (neg2 b175) b22
  have b14 : ¬ v 14 := u4x1 h.g4.c334 (neg2 b12) (neg2 b54) (neg2 b55)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b53 : v 53 := u5x1 h.g19.c2476 b49 (neg2 b90) b67 (neg2 b92)
  exact u4x4 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53) (neg2 b54)

theorem d8509 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 157 ∨ v 4 ∨ v 24 ∨ ¬ v 184 ∨ v 85 ∨ ¬ v 158 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b70 : ¬ v 70 := u3x1 h.g25.c3468 (neg2 b155) b4
  have b74 : ¬ v 74 := u3x1 h.g27.c3643 (neg2 b182) b24
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d8510 (v : Nat → Prop) (h : Inputs v) : v 224 ∨ ¬ v 43 ∨ ¬ v 225 ∨ v 57 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : ¬ v 224 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b3 : v 3 := u4x1 (d7991 v h) (neg2 b225) b49 b41
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b116 : ¬ v 116 := u14x0 (d8507 v h) b224 b27 b6 (neg2 b25) b41 (neg2 b225) b221 (neg2 b17) b235 b51 b49 b163 b5
  have b90 : ¬ v 90 := u13x0 (d8508 v h) b224 b6 b41 (neg2 b225) b221 (neg2 b17) b235 b51 b49 (neg2 b55) b163 b5
  have b92 : v 92 := u12x0 (d8498 v h) b90 b27 b6 (neg2 b25) (neg2 b3) (neg2 b17) b235 b51 b89 b163 b5
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b14 : ¬ v 14 := u4x0 h.g4.c336 (neg2 b16) (neg2 b55) (neg2 b56)
  have b4 : ¬ v 4 := u4x0 h.g3.c321 (neg2 b16) (neg2 b50) (neg2 b56)
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u8x0 (d8509 v h) b157 b4 b24 (neg2 b184) b85 (neg2 b158) b105
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b23 : v 23 := u5x0 h.g43.c5913 b127 b163 (neg2 b216) b235
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b39 : v 39 := u5x1 h.g43.c5906 b14 b47 (neg2 b216) b63
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d8511 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 225 ∨ v 57 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u4x1 (d7991 v h) (neg2 b225) b49 b41
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b224 : v 224 := u12x0 (d8510 v h) (neg2 b43) (neg2 b225) b57 b235 b51 b49 (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b92 : ¬ v 92 := u3x1 h.g31.c3920 (neg2 b224) b49
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b90 : v 90 := u12x1 (d8498 v h) b92 b27 b6 (neg2 b25) (neg2 b3) (neg2 b17) b235 b51 b89 b163 b5
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b176 : v 176 := u2x1 h.g50.c6951 (neg2 b324)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b174 : v 174 := u4x2 h.g27.c3606 (neg2 b176) b173 b175
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  exact u3x3 h.g27.c3593 (neg2 b174) (neg2 b75) b22

theorem d8512 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 43 ∨ ¬ v 225 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8513 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 87 ∨ v 85 ∨ v 43 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 55 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b3 : ¬ v 3 := u4x0 h.g3.c281 (neg2 b4) (neg2 b41) (neg2 b42)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b74 : ¬ v 74 := u3x1 h.g25.c3469 (neg2 b155) b18
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b47 : ¬ v 47 := u4x1 h.g8.c712 (neg2 b42) (neg2 b50) (neg2 b55)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  exact u5x5 h.g18.c2311 b43 b45 b74 b47 b48

theorem d8514 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 3 ∨ v 177 ∨ v 43 ∨ ¬ v 225 ∨ v 221 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ ¬ v 262 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b223 : ¬ v 223 := u3x0 h.g30.c3912 (neg2 b91) b49
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b14 : v 14 := u3x2 h.g45.c6444 (neg2 b262) (neg2 b180)
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b179 : v 179 := u4x3 h.g27.c3631 (neg2 b180) b177 b178
  exact u3x3 h.g27.c3630 (neg2 b179) (neg2 b96) b63

theorem d8515 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 198 ∨ v 177 ∨ v 43 ∨ ¬ v 225 ∨ v 221 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b91 : ¬ v 91 := u11x0 (d8514 v h) b3 b177 b43 (neg2 b225) b221 b51 b49 (neg2 b59) (neg2 b262) b105
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b6 : v 6 := u3x2 h.g28.c3733 (neg2 b196) (neg2 b70)
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b176 : v 176 := u2x1 h.g50.c6951 (neg2 b324)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b22 : ¬ v 22 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b19)
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  have b212 : ¬ v 212 := u5x3 h.g42.c5597 b22 b127 (neg2 b176) b235
  have b4 : ¬ v 4 := u4x0 h.g3.c319 (neg2 b12) (neg2 b50) (neg2 b54)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8516 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 6 ∨ v 198 ∨ v 51 ∨ ¬ v 199 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  exact u2x2 h.g28.c3739 (neg2 b197) b91

theorem d8517 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 101 ∨ ¬ v 88 ∨ ¬ v 41 ∨ v 43 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 55 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b47 : ¬ v 47 := u4x1 h.g8.c712 (neg2 b42) (neg2 b50) (neg2 b55)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2274 b43 b73 b47 (neg2 b88)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c711 (neg2 b42) (neg2 b46) (neg2 b50)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8518 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 177 ∨ v 57 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u7x0 (d8496 v h) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b153 : ¬ v 153 := u8x0 (d8504 v h) b57 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b43 : ¬ v 43 := u11x0 (d8511 v h) (neg2 b225) b57 b235 b51 b49 (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b3 : v 3 := u13x0 (d8515 v h) b198 b177 b43 (neg2 b225) b221 b235 b51 b49 (neg2 b59) b163 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  have b70 : ¬ v 70 := u6x0 (d8516 v h) b6 b198 b51 (neg2 b199) b5
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b42 : ¬ v 42 := u10x0 (d8517 v h) (neg2 b101) (neg2 b88) (neg2 b41) b43 (neg2 b17) b235 (neg2 b55) b163 b127
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b376 : v 376 := u4x1 h.g55.c7406 (neg2 b88) b377 b378
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b148 : v 148 := u2x1 h.g55.c7382 (neg2 b376)
  have b50 : v 50 := u3x2 h.g53.c7185 (neg2 b352) (neg2 b158)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b16 : v 16 := u3x2 h.g25.c3402 (neg2 b145) (neg2 b69)
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d8520 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 384 ∨ ¬ v 156 ∨ ¬ v 74 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 158 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8521 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 57 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u7x0 (d8496 v h) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b153 : ¬ v 153 := u8x0 (d8504 v h) b57 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b43 : ¬ v 43 := u11x0 (d8511 v h) (neg2 b225) b57 b235 b51 b49 (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b88 : ¬ v 88 := u9x0 (d8518 v h) b177 b57 b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u12x1 (d8513 v h) b88 b85 b43 (neg2 b225) (neg2 b17) b235 b51 b49 (neg2 b55) b163 b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b183 : v 183 := u4x3 h.g28.c3656 (neg2 b184) b181 b182
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b102 : ¬ v 102 := u8x0 (d8520 v h) b384 (neg2 b156) (neg2 b74) b57 (neg2 b59) (neg2 b158) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b40 : v 40 := u3x2 h.g27.c3653 (neg2 b183) (neg2 b83)
  exact u4x4 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50) (neg2 b56)

theorem d8522 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 85 ∨ v 43 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : v 42 := u3x2 h.g22.c3099 (neg2 b101) (neg2 b85)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b88 : ¬ v 88 := u10x2 (d8517 v h) (neg2 b42) (neg2 b101) (neg2 b41) b43 (neg2 b17) b235 (neg2 b55) b163 b127
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d8523 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 102 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 382 ∨ v 354 ∨ v 93 ∨ ¬ v 59 ∨ ¬ v 267 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  have b384 : ¬ v 384 := u3x0 h.g56.c7454 (neg2 b212) b62
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8524 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 308 ∨ v 305 ∨ v 69 ∨ v 94 ∨ ¬ v 18 ∨ v 210 ∨ ¬ v 70 ∨ v 93 ∨ v 209 ∨ ¬ v 59 ∨ ¬ v 267 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b96 : ¬ v 96 := u3x1 h.g30.c3837 (neg2 b211) b62
  have b72 : ¬ v 72 := u3x1 h.g30.c3832 (neg2 b211) b12
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  exact u5x5 h.g20.c2839 b58 b69 b62 (neg2 b95) b72

theorem d8525 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 94 ∨ v 42 ∨ ¬ v 18 ∨ ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 85 ∨ v 43 ∨ ¬ v 225 ∨ v 93 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b6 : ¬ v 6 := u13x0 (d8524 v h) b308 b305 b69 b94 (neg2 b18) b210 (neg2 b70) b93 b209 (neg2 b59) (neg2 b267) (neg2 b19)
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b294 : ¬ v 294 := u3x0 h.g47.c6704 (neg2 b230) b42
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b292 : v 292 := u4x1 h.g47.c6710 (neg2 b85) b293 b294
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b136 : v 136 := u2x1 h.g47.c6686 (neg2 b292)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b45 : ¬ v 45 := u4x2 h.g3.c303 (neg2 b10) (neg2 b12) (neg2 b46)
  exact u5x5 h.g40.c5311 b21 (neg2 b136) b45 b53 b235

theorem d8526 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 107 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 43 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 93 ∨ v 51 ∨ v 49 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b3 : v 3 := u16x0 (d8525 v h) b94 b42 (neg2 b18) (neg2 b107) (neg2 b70) (neg2 b85) b43 (neg2 b225) b93 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d8527 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 74 ∨ ¬ v 50 ∨ ¬ v 107 ∨ ¬ v 85 ∨ v 43 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ v 49 ∨ ¬ v 55 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b102 : v 102 := u11x0 (d8522 v h) (neg2 b85) b43 (neg2 b225) (neg2 b17) b235 b51 (neg2 b55) b163 b5 (neg2 b19)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2284 b43 (neg2 b85) b74 b48
  have b42 : ¬ v 42 := u4x0 h.g8.c712 (neg2 b47) (neg2 b50) (neg2 b55)
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b54 : ¬ v 54 := u4x2 h.g8.c726 (neg2 b46) (neg2 b47) (neg2 b55)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8528 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 308 ∨ v 305 ∨ ¬ v 50 ∨ ¬ v 70 ∨ ¬ v 225 ∨ v 51 ∨ v 49 ∨ ¬ v 267 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b54 : v 54 := u3x2 h.g55.c7421 (neg2 b380) (neg2 b176)
  exact u4x4 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50) (neg2 b54)

theorem d8529 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 6 ∨ v 3 ∨ v 67 ∨ ¬ v 70 ∨ ¬ v 225 ∨ v 49 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b53 : v 53 := u5x3 h.g40.c5268 b21 b127 b163 b61
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b56 : ¬ v 56 := u4x3 h.g4.c333 (neg2 b10) (neg2 b16) (neg2 b53)
  exact u5x5 h.g44.c6252 b24 b127 (neg2 b184) b56 b64

theorem d8530 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u7x0 (d8496 v h) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b17 : v 17 := u5x0 h.g33.c4211 b127 b163 b49 b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b153 : ¬ v 153 := u8x0 (d8504 v h) b57 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b43 : ¬ v 43 := u11x0 (d8511 v h) (neg2 b225) b57 b235 b51 b49 (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b85 : v 85 := u8x0 (d8521 v h) b57 b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b102 : v 102 := u11x0 (d8522 v h) (neg2 b85) b43 (neg2 b225) (neg2 b17) b235 b51 (neg2 b55) b163 b5 (neg2 b19)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u10x0 (d8523 v h) (neg2 b102) (neg2 b225) (neg2 b17) b382 b354 b93 (neg2 b59) (neg2 b267) (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b18 : ¬ v 18 := u14x0 (d8526 v h) (neg2 b107) (neg2 b102) (neg2 b85) b43 (neg2 b225) (neg2 b17) b93 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b3 : ¬ v 3 := u15x0 (d8527 v h) b74 (neg2 b50) (neg2 b107) (neg2 b85) b43 (neg2 b225) (neg2 b17) b235 b51 b49 (neg2 b55) b163 b5 (neg2 b19)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b6 : v 6 := u10x0 (d8528 v h) b308 b305 (neg2 b50) (neg2 b70) (neg2 b225) b51 b49 (neg2 b267) b5
  have b198 : ¬ v 198 := u11x0 (d8529 v h) (neg2 b6) b3 b67 (neg2 b70) (neg2 b225) b49 (neg2 b59) b163 b5 (neg2 b19)
  have b177 : v 177 := u13x2 (d8515 v h) b3 b198 b43 (neg2 b225) b221 b235 b51 b49 (neg2 b59) b163 b5 (neg2 b19)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b13 : v 13 := u2x1 (d7950 v h) (neg2 b177)
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b2 : ¬ v 2 := u4x0 h.g1.c152 (neg2 b13) (neg2 b50) (neg2 b55)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  exact u5x5 h.g18.c2283 b43 (neg2 b85) b74 b47 (neg2 b88)

theorem d8531 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u7x0 (d8496 v h) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u6x0 (d8497 v h) b51 b49 (neg2 b199) b35 b5
  have b57 : v 57 := u7x0 (d8530 v h) b49 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : v 17 := u5x0 h.g33.c4209 b127 b163 b49 b235
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d8532 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 49 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8533 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 3 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 55 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b194 : ¬ v 194 := u5x3 h.g35.c4450 b18 b127 b163 b235
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b48 : ¬ v 48 := u7x0 (d8532 v h) (neg2 b41) (neg2 b17) b235 (neg2 b49) b163 b127
  have b46 : v 46 := u5x2 h.g17.c2194 b42 b69 b47 b48
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8535 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 115 ∨ v 197 ∨ ¬ v 225 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b50 : ¬ v 50 := u9x0 (d8533 v h) b3 (neg2 b225) (neg2 b17) b235 (neg2 b49) (neg2 b55) b163 b127
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u7x7 (d8379 v h) (neg2 b18) (neg2 b33) (neg2 b1) (neg2 b17) (neg2 b49) (neg2 b59) (neg2 b19)

theorem d8537 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 49 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8538 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 55 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b10 : ¬ v 10 := u7x0 (d8537 v h) (neg2 b3) (neg2 b17) b235 (neg2 b49) b163 b127
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8539 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 17 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : ¬ v 3 := u9x0 (d8538 v h) (neg2 b70) (neg2 b17) b235 (neg2 b49) (neg2 b55) b163 b127 (neg2 b19)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b106 : ¬ v 106 := u10x0 (d8523 v h) (neg2 b102) (neg2 b225) (neg2 b17) b382 b354 b93 (neg2 b59) (neg2 b267) (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u13x13 (d8535 v h) b3 b115 b197 (neg2 b225) (neg2 b70) (neg2 b17) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)

theorem d8540 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 158 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d8541 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 41 ∨ ¬ v 43 ∨ v 1 ∨ v 114 ∨ v 66 ∨ v 57 ∨ ¬ v 59 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d8543 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b102 : ¬ v 102 := u9x0 (d8539 v h) (neg2 b17) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b10 : ¬ v 10 := u7x0 (d8537 v h) (neg2 b3) (neg2 b17) b235 (neg2 b49) b163 b127
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b1 : ¬ v 1 := u7x0 (d8540 v h) (neg2 b2) (neg2 b17) b235 (neg2 b49) (neg2 b158) b127
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b43 : v 43 := u5x2 h.g36.c4688 b5 b35 b51 b225
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b198 : ¬ v 198 := u10x0 (d8541 v h) b41 (neg2 b43) b1 b114 b66 b57 (neg2 b59) b35 b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d8544 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 43 ∨ v 66 ∨ ¬ v 74 ∨ v 67 ∨ v 17 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u8x2 (d8246 v h) b68 b17 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b41 : v 41 := u8x3 (d7778 v h) b67 b66 (neg2 b74) b17 b68 (neg2 b43) (neg2 b19)
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d8545 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 68 ∨ v 114 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d8546 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ ¬ v 197 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : v 153 := u5x2 h.g36.c4670 b5 b35 b51 b225
  have b43 : v 43 := u5x2 h.g36.c4688 b5 b35 b51 b225
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b250 : v 250 := u6x3 (d8401 v h) (neg2 b68) b214 b180 b13 b249
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b70 : ¬ v 70 := u3x1 h.g32.c4081 (neg2 b250) b14
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b2 : v 2 := u4x2 (d7851 v h) b70 b13 (neg2 b68)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : ¬ v 18 := u4x2 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b22)
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d8547 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 1 ∨ ¬ v 197 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b56 : v 56 := u5x4 h.g19.c2597 b51 b73 b54 (neg2 b91)
  have b76 : v 76 := u5x4 h.g19.c2595 b51 b73 b54 (neg2 b91)
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b37 : v 37 := u5x1 h.g40.c5172 b9 b45 b189 b61
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b40 : ¬ v 40 := u4x1 h.g7.c651 (neg2 b33) (neg2 b49) (neg2 b56)
  exact u5x5 h.g16.c1950 b35 b73 b38 b39 b40

theorem d8548 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 47 ∨ ¬ v 41 ∨ v 43 ∨ ¬ v 1 ∨ ¬ v 91 ∨ v 73 ∨ v 51 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b56 : v 56 := u5x4 h.g19.c2597 b51 b73 b54 (neg2 b91)
  have b48 : v 48 := u5x4 h.g18.c2275 b43 b73 b46 b47
  exact u4x4 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49) (neg2 b56)

theorem d8549 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 197 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : v 225 := u9x0 (d8546 v h) (neg2 b197) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b43 : ¬ v 43 := u10x0 (d8547 v h) (neg2 b1) (neg2 b197) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b11 : ¬ v 11 := u9x0 (d8548 v h) b47 (neg2 b41) b43 (neg2 b1) (neg2 b91) b73 b51 (neg2 b49)
  have b15 : v 15 := u5x4 h.g9.c893 b5 b73 b11 b13
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b46 : v 46 := u5x2 h.g18.c2275 b43 b73 b47 b48
  have b54 : v 54 := u5x2 h.g19.c2597 b51 b73 (neg2 b91) b56
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d8550 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b225 : v 225 := u9x0 (d8546 v h) (neg2 b197) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u9x0 (d8549 v h) (neg2 b197) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b43 : ¬ v 43 := u8x1 (d8544 v h) b68 b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b54 : v 54 := u5x2 h.g19.c2595 b51 b73 (neg2 b91) b76
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d8552 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 64 ∨ ¬ v 76 ∨ ¬ v 54 ∨ v 17 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2898 b61 b62 b63 b64
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  exact u7x7 (d7601 v h) b235 b163 b17 b127 (neg2 b58) b18 (neg2 b57)

theorem d8553 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 116 ∨ v 1 ∨ v 17 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b115 : v 115 := u4x2 (d8280 v h) b1 b116 (neg2 b66)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d8554 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 41 ∨ v 43 ∨ v 1 ∨ v 17 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b48 : v 48 := u5x4 h.g18.c2275 b43 b73 b46 b47
  have b76 : v 76 := u5x4 h.g18.c2273 b43 b73 b46 b47
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b67 : v 67 := u13x1 (d8552 v h) b66 b64 (neg2 b76) (neg2 b54) b17 b235 (neg2 b49) (neg2 b55) (neg2 b59) b163 b127 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b114 : v 114 := u4x2 (d7748 v h) b1 b116 (neg2 b67)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u3x1 h.g23.c3204 (neg2 b114) b17
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d8555 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 274 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b330 : v 330 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b180 : v 180 := u2x1 h.g50.c7001 (neg2 b330)
  have b9 : v 9 := u3x2 h.g51.c7006 (neg2 b330) (neg2 b172)
  have b14 : v 14 := u3x2 h.g45.c6444 (neg2 b262) (neg2 b180)
  have b13 : v 13 := u3x2 h.g46.c6543 (neg2 b274) (neg2 b180)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d8556 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 43 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b54 : ¬ v 54 := u12x0 (d8554 v h) (neg2 b41) b43 b1 b17 b235 (neg2 b49) (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u3x2 h.g46.c6539 (neg2 b274) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g46.c6538 (neg2 b274) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b38 : v 38 := u5x1 h.g41.c5479 b11 b153 b189 b62
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b34 : ¬ v 34 := u4x2 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b38)
  have b75 : v 75 := u5x3 h.g19.c2593 b51 b73 b54 (neg2 b92)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b74 : ¬ v 74 := u3x1 h.g23.c3204 (neg2 b114) b17
  have b76 : v 76 := u5x4 h.g14.c1686 b27 b73 b74 b31
  exact u3x3 h.g30.c3916 (neg2 b224) (neg2 b76) b17

theorem d8557 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 13 ∨ ¬ v 2 ∨ ¬ v 172 ∨ v 47 ∨ v 43 ∨ v 73 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b88 : ¬ v 88 := u5x4 h.g18.c2256 b43 b73 b74 b47
  have b48 : v 48 := u5x4 h.g18.c2257 b43 b73 b74 b47
  have b15 : v 15 := u4x3 (d7879 v h) b74 b13 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d8558 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 74 ∨ v 355 ∨ v 354 ∨ v 67 ∨ v 62 ∨ ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 225 ∨ v 1 ∨ v 17 ∨ ¬ v 262 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d8559 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u3x2 h.g46.c6539 (neg2 b274) (neg2 b158)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b54 : ¬ v 54 := u12x0 (d8554 v h) (neg2 b41) b43 b1 b17 b235 (neg2 b49) (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b330 : ¬ v 330 := u3x0 (d8555 v h) (neg2 b274) (neg2 b262)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b13 : ¬ v 13 := u10x0 (d8556 v h) b43 b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b74 : v 74 := u8x0 (d8557 v h) b13 (neg2 b2) (neg2 b172) b47 b43 b73 b5
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b76 : ¬ v 76 := u13x0 (d8558 v h) (neg2 b74) b355 b354 b67 b62 (neg2 b22) (neg2 b10) (neg2 b225) b1 b17 (neg2 b262) b5
  have b66 : ¬ v 66 := u4x1 (d7886 v h) b76 b13 b5
  have b75 : v 75 := u5x3 h.g19.c2592 b51 b73 b54 b76
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b18 : ¬ v 18 := u4x2 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b22)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  exact u5x5 h.g21.c2897 b58 b61 b62 b63 (neg2 b96)

theorem d8560 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 67 ∨ ¬ v 74 ∨ v 13 ∨ ¬ v 43 ∨ v 1 ∨ v 197 ∨ v 17 ∨ v 51 ∨ ¬ v 59 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u4x1 (d7886 v h) b76 b13 b5
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u5x5 h.g19.c2583 b51 b73 (neg2 b90) b75 b76

theorem d8561 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 172 ∨ ¬ v 74 ∨ v 13 ∨ ¬ v 43 ∨ v 1 ∨ v 197 ∨ v 17 ∨ v 51 ∨ ¬ v 59 ∨ ¬ v 267 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b357 : ¬ v 357 := u2x0 (d8081 v h) b1
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b330 : ¬ v 330 := u3x0 (d8555 v h) (neg2 b274) (neg2 b262)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b76 : v 76 := u13x0 (d8560 v h) b67 (neg2 b74) b13 (neg2 b43) b1 b197 b17 b51 (neg2 b59) (neg2 b199) b5 (neg2 b19)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b358 : v 358 := u5x2 h.g53.c7257 (neg2 b68) b357 b359 b360
  have b184 : v 184 := u2x1 h.g53.c7233 (neg2 b358)
  have b9 : v 9 := u3x2 h.g53.c7238 (neg2 b358) (neg2 b172)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b15 : v 15 := u3x2 h.g46.c6544 (neg2 b274) (neg2 b184)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d8562 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 74 ∨ v 13 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b43 : v 43 := u9x0 (d8559 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b274 : ¬ v 274 := u3x0 h.g46.c6538 (neg2 b153) b1
  have b330 : ¬ v 330 := u3x0 h.g50.c7002 (neg2 b153) b1
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b76 : v 76 := u13x0 (d8560 v h) b67 (neg2 b74) b13 (neg2 b43) b1 b197 b17 b51 (neg2 b59) (neg2 b199) b5 (neg2 b19)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d8563 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 13 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : v 43 := u9x0 (d8559 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : ¬ v 153 := u11x0 (d8562 v h) (neg2 b74) b13 b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : ¬ v 172 := u13x1 (d8561 v h) (neg2 b225) (neg2 b74) b13 (neg2 b43) b1 b197 b17 b51 (neg2 b59) (neg2 b267) b5 (neg2 b19)
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d8564 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u9x0 (d8559 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u10x0 (d8563 v h) b13 b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u4x0 (d7877 v h) b74 b13 b5
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d8565 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 107 ∨ ¬ v 43 ∨ v 1 ∨ v 197 ∨ v 17 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b41 : v 41 := u5x0 h.g17.c2141 b45 b66 b67 b68
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d8566 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 76 ∨ v 74 ∨ v 1 ∨ v 197 ∨ v 17 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  exact u7x7 (d8426 v h) b68 b57 b66 b17 b67 (neg2 b59) (neg2 b19)

theorem d8567 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u9x0 (d8564 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b43 : v 43 := u9x0 (d8559 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b76 : ¬ v 76 := u10x0 (d8565 v h) (neg2 b107) (neg2 b43) b1 b197 b17 (neg2 b59) b35 b5 (neg2 b19)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b116 : v 116 := u11x0 (d8566 v h) b76 b74 b1 b197 b17 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b2 : ¬ v 2 := u4x0 h.g1.c152 (neg2 b13) (neg2 b50) (neg2 b55)
  have b34 : ¬ v 34 := u4x0 h.g7.c656 (neg2 b39) (neg2 b50) (neg2 b55)
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d8568 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 67 ∨ ¬ v 74 ∨ ¬ v 43 ∨ v 1 ∨ v 197 ∨ v 17 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b66 : v 66 := u8x2 (d8544 v h) b68 (neg2 b43) (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u3x3 h.g28.c3732 (neg2 b196) (neg2 b66) b5

theorem d8569 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 76 ∨ ¬ v 74 ∨ ¬ v 43 ∨ v 1 ∨ v 197 ∨ v 17 ∨ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b116 : ¬ v 116 := u11x0 (d8568 v h) b67 (neg2 b74) (neg2 b43) b1 b197 b17 (neg2 b59) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b90 : ¬ v 90 := u5x2 h.g19.c2583 b51 b73 b75 b76
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d8570 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 114 ∨ v 1 ∨ v 197 ∨ v 51 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d8571 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b43 : v 43 := u9x0 (d8559 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b74 : v 74 := u9x0 (d8567 v h) b1 b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b67 : ¬ v 67 := u8x0 (d8570 v h) b114 b1 b197 b51 (neg2 b199) b35 b5
  have b116 : ¬ v 116 := u11x0 (d8568 v h) b67 (neg2 b74) (neg2 b43) b1 b197 b17 (neg2 b59) b35 b5 (neg2 b19)
  have b76 : v 76 := u12x1 (d8569 v h) b67 (neg2 b74) (neg2 b43) b1 b197 b17 b51 (neg2 b59) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u5x0 (d8553 v h) b116 b1 b17 b5
  have b107 : ¬ v 107 := u10x1 (d8565 v h) (neg2 b76) (neg2 b43) b1 b197 b17 (neg2 b59) b35 b5 (neg2 b19)
  have b68 : v 68 := u8x0 (d8544 v h) (neg2 b43) b66 (neg2 b74) b67 b17 (neg2 b59) (neg2 b19)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d8573 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 67 ∨ ¬ v 43 ∨ v 17 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d8574 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 13 ∨ ¬ v 1 ∨ v 235 ∨ ¬ v 49 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b15 : v 15 := u4x3 (d7888 v h) (neg2 b66) b13 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  exact u5x5 h.g35.c4453 b18 b127 b163 b50 b235

theorem d8575 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 43 ∨ v 13 ∨ ¬ v 1 ∨ v 197 ∨ v 235 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b2 : ¬ v 2 := u4x1 h.g1.c141 (neg2 b1) (neg2 b49) (neg2 b50)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u4x0 (d7851 v h) b13 b2 (neg2 b68)
  have b12 : v 12 := u5x0 h.g41.c5530 b122 b46 b54 b62
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d8576 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 106 ∨ ¬ v 67 ∨ ¬ v 43 ∨ ¬ v 1 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 55 ∨ v 331 ∨ v 275 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b53 : ¬ v 53 := u9x5 (d8178 v h) (neg2 b49) (neg2 b55) (neg2 b1) b331 b275 (neg2 b67) b330 b274
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b230 : ¬ v 230 := u3x1 h.g51.c7019 (neg2 b332) b2
  have b21 : v 21 := u5x0 h.g40.c5266 b127 b163 b53 b235
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u5x5 h.g40.c5203 b10 b122 b45 b53 b230

theorem d8578 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 92 ∨ ¬ v 67 ∨ v 68 ∨ v 66 ∨ ¬ v 1 ∨ v 17 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 267 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b75 : ¬ v 75 := u5x3 h.g12.c1331 b17 b21 b66 b68
  have b54 : v 54 := u5x2 h.g19.c2593 b51 b73 b75 (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b22 : ¬ v 22 := u4x0 h.g5.c474 (neg2 b23) (neg2 b54) (neg2 b55)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b76 : v 76 := u4x0 (d7892 v h) (neg2 b67) b11 b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d8579 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 21 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 198 ∨ ¬ v 106 ∨ v 68 ∨ v 66 ∨ ¬ v 1 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  exact u6x6 (d7588 v h) b25 b29 b80 b68 b78 b66

theorem d8580 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 1 ∨ v 197 ∨ v 17 ∨ v 235 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b66 : ¬ v 66 := u7x0 (d8574 v h) b13 (neg2 b1) b235 (neg2 b49) b163 b5
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b68 : ¬ v 68 := u12x0 (d8575 v h) (neg2 b43) b13 (neg2 b1) b197 b235 b51 (neg2 b49) (neg2 b59) b163 b5 (neg2 b19)
  have b67 : v 67 := u7x2 (d8573 v h) b66 b68 (neg2 b43) b17 (neg2 b59) (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b2 : v 2 := u13x0 (d8576 v h) (neg2 b106) (neg2 b67) (neg2 b43) (neg2 b1) b235 (neg2 b49) (neg2 b55) b331 b275 b163 b127 (neg2 b19)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b21 : v 21 := u12x0 (d8578 v h) (neg2 b92) (neg2 b67) b68 b66 (neg2 b1) b17 b51 (neg2 b49) (neg2 b55) (neg2 b267) b5
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : v 37 := u5x1 h.g40.c5172 b9 b45 b189 b61
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b26 : ¬ v 26 := u10x0 (d8579 v h) (neg2 b21) (neg2 b18) (neg2 b2) (neg2 b198) (neg2 b106) b68 b66 (neg2 b1) (neg2 b19)
  exact u5x5 h.g36.c4599 b26 b34 (neg2 b158) b50 b58

theorem d8581 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 43 ∨ v 13 ∨ v 197 ∨ v 189 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b39 : v 39 := u5x1 h.g43.c5821 b13 b47 b189 (neg2 b252)
  have b33 : ¬ v 33 := u4x0 h.g7.c650 (neg2 b39) (neg2 b49) (neg2 b55)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d8582 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 23 ∨ v 347 ∨ v 81 ∨ v 179 ∨ v 84 ∨ v 177 ∨ v 346 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b345 : v 345 := u4x1 h.g52.c7149 (neg2 b83) b346 b347
  exact u2x2 h.g52.c7125 (neg2 b345) b180

theorem d8583 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 67 ∨ v 43 ∨ v 66 ∨ v 13 ∨ v 189 ∨ v 17 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b39 : v 39 := u5x1 h.g43.c5822 b13 b47 b189 b63
  have b33 : ¬ v 33 := u4x0 h.g7.c650 (neg2 b39) (neg2 b49) (neg2 b55)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b106 : ¬ v 106 := u9x0 (d8582 v h) b23 b347 b81 b179 b84 b177 b346 b35
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b18 : v 18 := u3x2 h.g51.c7069 (neg2 b338) (neg2 b158)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d8584 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u8x0 (d8543 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b197 : ¬ v 197 := u8x0 (d8550 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b1 : v 1 := u8x0 (d8571 v h) b235 b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b66 : ¬ v 66 := u7x0 (d8574 v h) b13 (neg2 b1) b235 (neg2 b49) b163 b5
  have b43 : ¬ v 43 := u12x0 (d8580 v h) (neg2 b1) b197 b17 b235 b51 (neg2 b49) (neg2 b55) (neg2 b59) b163 b5 (neg2 b19)
  have b67 : ¬ v 67 := u11x0 (d8581 v h) b43 b13 b197 b189 b51 (neg2 b49) (neg2 b55) (neg2 b199) b35 b5
  have b198 : ¬ v 198 := u12x0 (d8583 v h) b67 b43 b66 b13 b189 b17 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b2 : ¬ v 2 := u4x1 h.g1.c141 (neg2 b1) (neg2 b49) (neg2 b50)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8585 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ v 197 ∨ v 67 ∨ v 13 ∨ v 180 ∨ v 14 ∨ ¬ v 3 ∨ ¬ v 43 ∨ v 51 ∨ ¬ v 59 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  exact u7x7 (d8573 v h) b66 b68 b67 (neg2 b43) b17 (neg2 b59) (neg2 b19)

theorem d8586 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 102 ∨ v 116 ∨ v 234 ∨ ¬ v 92 ∨ v 13 ∨ v 115 ∨ v 355 ∨ v 14 ∨ v 381 ∨ ¬ v 43 ∨ ¬ v 235 ∨ ¬ v 49 ∨ ¬ v 59 ∨ ¬ v 158 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b1 : v 1 := u4x0 (d8280 v h) b116 b115 (neg2 b66)
  have b23 : v 23 := u4x2 (d8473 v h) b13 (neg2 b66) b5
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b379 : v 379 := u4x1 h.g55.c7431 (neg2 b92) b380 b381
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b122 : ¬ v 122 := u3x1 h.g55.c7409 (neg2 b379) b50
  exact u5x5 h.g43.c5852 b14 b122 b47 (neg2 b216) b63

theorem d8587 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ ¬ v 19 ∨ ¬ v 43 ∨ v 67 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u7x4 (d8573 v h) b66 b68 b67 (neg2 b43) (neg2 b59) (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d8588 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 14 ∨ ¬ v 235 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b43 : v 43 := u5x2 h.g36.c4689 b5 b35 b51 (neg2 b235)
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : v 198 := u13x0 (d8585 v h) b197 b67 b13 b180 b14 (neg2 b3) (neg2 b43) b51 (neg2 b59) (neg2 b199) b5 (neg2 b19)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b66 : v 66 := u6x0 (d8587 v h) b68 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b102 : ¬ v 102 := u17x1 (d8586 v h) (neg2 b66) b116 b234 (neg2 b92) b13 b115 b355 b14 b381 (neg2 b43) (neg2 b235) (neg2 b49) (neg2 b59) (neg2 b158) b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d8589 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b235 : v 235 := u7x0 (d8584 v h) b51 (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b13 : v 13 := u9x0 (d8588 v h) b14 (neg2 b235) b51 (neg2 b49) (neg2 b59) b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6538 (neg2 b153) b1
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d8590 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 153 ∨ v 276 ∨ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6538 (neg2 b153) b1
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d8591 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u6x0 (d8589 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b67 : v 67 := u9x5 (d8460 v h) b13 b180 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d8592 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 57 ∨ v 17 ∨ v 23 ∨ v 63 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b67 : v 67 := u8x1 (d8487 v h) b13 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b66 : ¬ v 66 := u4x1 (d8473 v h) b13 b23 b5
  have b68 : v 68 := u8x0 (d8232 v h) b17 b57 b23 b63 b66 (neg2 b59) (neg2 b19)
  have b74 : v 74 := u4x0 (d7875 v h) (neg2 b67) b5 (neg2 b68)
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b180 : v 180 := u5x2 (d8456 v h) (neg2 b68) b13 b23 b5
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d8593 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 1 ∨ v 57 ∨ v 17 ∨ v 23 ∨ v 63 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : v 68 := u8x0 (d8232 v h) b17 b57 b23 b63 b66 (neg2 b59) (neg2 b19)
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d8594 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 235 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c771 (neg2 b51) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8595 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 235 ∨ v 57 ∨ v 17 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u7x0 (d8594 v h) b235 (neg2 b51) (neg2 b59) b163 b127 (neg2 b19)
  have b56 : ¬ v 56 := u8x0 (d8254 v h) b17 b57 b66 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  exact u4x4 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59) (neg2 b64)

theorem d8596 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : v 49 := u6x0 (d8531 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b51 : v 51 := u6x0 (d8589 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b235 : ¬ v 235 := u6x0 (d8591 v h) (neg2 b55) (neg2 b59) b35 b5 (neg2 b19)
  have b13 : v 13 := u9x0 (d8592 v h) b57 b17 b23 b63 (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b67 : ¬ v 67 := u9x0 (d8593 v h) b1 b57 b17 b23 b63 (neg2 b59) b5 (neg2 b19)
  have b61 : ¬ v 61 := u7x0 (d8594 v h) b235 (neg2 b51) (neg2 b59) b163 b127 (neg2 b19)
  have b66 : v 66 := u10x0 (d8595 v h) b67 b235 b57 b17 (neg2 b51) (neg2 b59) b163 b127 (neg2 b19)
  have b116 : v 116 := u5x1 (d8553 v h) (neg2 b66) b1 b17 b5
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b62 : v 62 := u5x2 h.g20.c2809 b57 b61 b67 b68
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8597 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 235 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8598 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 57 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u7x0 (d8594 v h) b235 (neg2 b51) (neg2 b59) b163 b127 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b62 : ¬ v 62 := u7x0 (d8597 v h) b235 (neg2 b51) (neg2 b59) b163 b127 (neg2 b19)
  have b64 : v 64 := u5x4 h.g20.c2817 b57 b61 b62 b63
  have b56 : ¬ v 56 := u4x1 h.g9.c774 (neg2 b51) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8599 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 61 ∨ ¬ v 1 ∨ v 355 ∨ ¬ v 3 ∨ ¬ v 43 ∨ ¬ v 235 ∨ v 57 ∨ ¬ v 66 ∨ v 67 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b68 : v 68 := u5x4 h.g20.c2809 b57 b61 b62 b67
  have b64 : v 64 := u5x4 h.g20.c2811 b57 b61 b62 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2810 b57 b61 b62 b67
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b13 : v 13 := u4x1 (d7887 v h) (neg2 b66) b5 (neg2 b68)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b15 : v 15 := u6x0 (d8288 v h) b255 b219 b183 b253 (neg2 b66)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b63 : ¬ v 63 := u4x2 h.g2.c196 (neg2 b13) (neg2 b15) (neg2 b64)
  have b58 : ¬ v 58 := u4x2 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b64)
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b23 : v 23 := u5x0 h.g43.c5918 b127 b163 b55 b63
  have b194 : ¬ v 194 := u3x1 h.g53.c7218 (neg2 b356) b58
  have b351 : v 351 := u4x1 h.g53.c7199 (neg2 b91) b352 b353
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b144 : ¬ v 144 := u5x1 h.g43.c5876 b14 b47 b194 b63
  exact u2x2 h.g53.c7175 (neg2 b351) b144

theorem d8600 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 364 ∨ v 280 ∨ v 277 ∨ v 361 ∨ v 122 ∨ v 54 ∨ v 362 ∨ v 278 ∨ ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 43 ∨ v 57 ∨ ¬ v 2 ∨ v 55 ∨ ¬ v 59 ∨ ¬ v 199 ∨ v 163 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b14 : v 14 := u5x0 h.g43.c5855 b122 b47 b55 b63
  have b6 : ¬ v 6 := u4x0 h.g2.c213 (neg2 b14) (neg2 b19) (neg2 b23)
  have b17 : ¬ v 17 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b23)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d8601 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 43 ∨ v 57 ∨ ¬ v 66 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g8.c744 (neg2 b43) (neg2 b59) (neg2 b62)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b248 : ¬ v 248 := u5x4 h.g42.c5592 b22 b127 b163 b54
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b122 : ¬ v 122 := u3x1 h.g48.c6796 (neg2 b305) b4
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b230 : v 230 := u5x4 h.g41.c5555 b12 (neg2 b140) b46 b54
  have b361 : ¬ v 361 := u3x0 h.g54.c7264 (neg2 b140) b12
  have b277 : ¬ v 277 := u3x0 h.g46.c6567 (neg2 b140) b12
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b364 : ¬ v 364 := u3x0 h.g54.c7284 (neg2 b230) b4
  have b23 : ¬ v 23 := u19x0 (d8600 v h) b364 b280 b277 b361 b122 b54 b362 b278 (neg2 b1) (neg2 b3) (neg2 b43) b57 (neg2 b2) b55 (neg2 b59) (neg2 b199) b163 (neg2 b19)
  have b63 : v 63 := u5x4 h.g43.c5918 b23 b127 b163 b55
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  exact u4x4 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62) (neg2 b63)

theorem d8602 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 244 ∨ v 208 ∨ ¬ v 61 ∨ v 62 ∨ v 278 ∨ v 355 ∨ v 354 ∨ v 93 ∨ ¬ v 66 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b63 : v 63 := u5x4 h.g43.c5918 b23 b127 b163 b55
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b172 : v 172 := u4x1 h.g39.c5097 b136 b208 b244
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b71 : v 71 := u5x3 h.g20.c2837 b58 b69 b62 (neg2 b96)
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  exact u3x3 h.g22.c3145 (neg2 b107) (neg2 b71) b6

theorem d8603 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 47 ∨ v 63 ∨ ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 153 ∨ v 375 ∨ ¬ v 2 ∨ v 83 ∨ ¬ v 102 ∨ v 55 ∨ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b39 : v 39 := u5x1 h.g43.c5909 b14 b47 b55 b63
  have b33 : ¬ v 33 := u4x2 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b373 : ¬ v 373 := u3x0 h.g55.c7358 (neg2 b153) b33
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  exact u4x4 h.g55.c7381 (neg2 b84) b373 b374 b375

theorem d8604 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 1 ∨ v 291 ∨ ¬ v 2 ∨ ¬ v 158 ∨ v 290 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b289 : v 289 := u4x1 h.g47.c6685 (neg2 b81) b290 b291
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  exact u3x3 h.g47.c6663 (neg2 b289) (neg2 b158) b34

theorem d8605 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 66 ∨ v 67 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b235 : v 235 := u8x0 (d8598 v h) b57 (neg2 b51) b55 (neg2 b59) b163 b127 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b62 : ¬ v 62 := u12x0 (d8601 v h) (neg2 b1) (neg2 b3) (neg2 b43) b57 (neg2 b66) (neg2 b51) b55 (neg2 b59) b163 b5 (neg2 b19)
  have b61 : v 61 := u15x1 (d8599 v h) b62 (neg2 b1) b355 (neg2 b3) (neg2 b43) (neg2 b235) b57 (neg2 b66) b67 b55 (neg2 b59) b163 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c771 (neg2 b51) (neg2 b59) (neg2 b61)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b244 : ¬ v 244 := u5x4 h.g40.c5267 b21 b127 b163 b53
  have b23 : v 23 := u14x0 (d8602 v h) b244 b208 (neg2 b61) b62 b278 b355 b354 b93 (neg2 b66) b55 (neg2 b59) b163 b5
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b13 : ¬ v 13 := u12x0 (d8603 v h) b47 b63 (neg2 b1) (neg2 b3) (neg2 b153) b375 (neg2 b2) b83 (neg2 b102) b55 b374
  have b15 : v 15 := u4x3 (d7888 v h) (neg2 b66) b13 b5
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  exact u3x3 h.g49.c6894 (neg2 b317) (neg2 b153) b33

theorem d8606 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 67 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b57 : v 57 := u8x0 (d8605 v h) (neg2 b66) b67 (neg2 b51) (neg2 b59) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b139 : v 139 := u4x3 h.g24.c3374 (neg2 b140) b137 b138
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b72 : ¬ v 72 := u3x1 h.g24.c3368 (neg2 b139) b12
  have b277 : ¬ v 277 := u3x0 h.g46.c6567 (neg2 b140) b12
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  exact u5x5 h.g46.c6594 (neg2 b69) b277 b278 b279 b280

theorem d8608 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 2 ∨ ¬ v 1 ∨ ¬ v 153 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g55.c7359 (neg2 b373) (neg2 b158)
  have b33 : v 33 := u3x2 h.g55.c7358 (neg2 b373) (neg2 b153)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d8609 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 102 ∨ ¬ v 2 ∨ ¬ v 1 ∨ ¬ v 153 ∨ v 319 ∨ v 318 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  exact u3x3 h.g49.c6894 (neg2 b317) (neg2 b153) b33

theorem d8610 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 2 ∨ ¬ v 1 ∨ ¬ v 153 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g52.c7126 (neg2 b345) (neg2 b153)
  have b34 : v 34 := u3x2 h.g52.c7127 (neg2 b345) (neg2 b158)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d8611 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 1 ∨ ¬ v 153 ∨ v 375 ∨ v 347 ∨ v 319 ∨ v 291 ∨ ¬ v 158 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 290 ∨ v 35 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b373 : ¬ v 373 := u5x0 (d8608 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b345 : ¬ v 345 := u5x0 (d8610 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b102 : ¬ v 102 := u7x1 (d8609 v h) (neg2 b82) (neg2 b2) (neg2 b1) (neg2 b153) b319 b318
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d8612 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 67 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u7x0 (d8606 v h) b67 (neg2 b51) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u5x2 h.g36.c4686 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b68 : v 68 := u6x1 (d8587 v h) b66 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b2 : ¬ v 2 := u14x0 (d8611 v h) (neg2 b1) (neg2 b153) b375 b347 b319 b291 (neg2 b158) b374 b346 b318 b290 b35 b105
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b358 : ¬ v 358 := u3x0 h.g53.c7235 (neg2 b158) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b147 : v 147 := u4x3 h.g25.c3424 (neg2 b148) b145 b146
  have b83 : v 83 := u2x1 h.g25.c3416 (neg2 b147)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u5x5 (d7766 v h) (neg2 b102) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)

theorem d8613 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 51 ∨ ¬ v 19 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u8x1 (d8598 v h) b235 (neg2 b51) b55 (neg2 b59) b163 b127 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  exact u4x4 (d7999 v h) b49 b235 b17 b163

theorem d8614 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b235 : v 235 := u7x0 (d8613 v h) (neg2 b51) (neg2 b19) b55 (neg2 b59) b163 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b67 : v 67 := u7x1 (d8612 v h) (neg2 b235) (neg2 b51) (neg2 b59) b35 b5 (neg2 b19)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b2 : ¬ v 2 := u14x0 (d8611 v h) (neg2 b1) (neg2 b153) b375 b347 b319 b291 (neg2 b158) b374 b346 b318 b290 b35 b105
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  exact u5x5 h.g33.c4211 b17 b127 b163 b49 b57

theorem d8615 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 232 ∨ v 196 ∨ ¬ v 235 ∨ v 51 ∨ ¬ v 199 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : ¬ v 92 := u3x1 h.g31.c3986 (neg2 b234) b51
  exact u2x2 h.g29.c3747 (neg2 b198) b92

theorem d8616 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 66 ∨ ¬ v 102 ∨ ¬ v 43 ∨ ¬ v 235 ∨ v 51 ∨ ¬ v 59 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b67 : ¬ v 67 := u7x0 (d8615 v h) b232 b196 (neg2 b235) b51 (neg2 b199) b5
  have b68 : v 68 := u6x1 (d8587 v h) b66 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : ¬ v 91 := u3x1 h.g31.c3978 (neg2 b233) b51
  exact u2x2 h.g28.c3739 (neg2 b197) b91

theorem d8617 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b43 : v 43 := u5x2 h.g36.c4689 b5 b35 b51 (neg2 b235)
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b2 : ¬ v 2 := u14x0 (d8611 v h) (neg2 b1) (neg2 b153) b375 b347 b319 b291 (neg2 b158) b374 b346 b318 b290 b35 b105
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b358 : ¬ v 358 := u3x0 h.g53.c7235 (neg2 b158) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b106 : ¬ v 106 := u10x0 (d8616 v h) b66 (neg2 b102) (neg2 b43) (neg2 b235) b51 (neg2 b59) (neg2 b199) b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b68 : v 68 := u6x1 (d8587 v h) b66 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b146 : v 146 := u4x2 h.g25.c3424 (neg2 b148) b145 b147
  exact u2x2 h.g25.c3408 (neg2 b146) b82

theorem d8618 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 14 ∨ ¬ v 90 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b47 : v 47 := u5x2 h.g43.c5855 b14 b122 b55 b63
  have b43 : ¬ v 43 := u4x2 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b47)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b17 : ¬ v 17 := u4x0 h.g5.c426 (neg2 b23) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b92 : ¬ v 92 := u5x4 h.g19.c2590 b51 b73 (neg2 b90) b55
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  exact u4x4 h.g30.c3863 (neg2 b216) b213 b214 b215

theorem d8619 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 225 ∨ v 43 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 50 ∨ v 198 ∨ ¬ v 23 ∨ v 235 ∨ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b17 : v 17 := u5x0 h.g33.c4209 b127 b163 b49 b235
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  exact u13x13 (d8515 v h) b3 b198 b177 b43 (neg2 b225) b221 b235 b51 b49 (neg2 b59) b163 b5 (neg2 b19)

theorem d8620 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 196 ∨ v 198 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b2 : v 2 := u7x0 (d8618 v h) b14 (neg2 b90) (neg2 b59) b35 b5 (neg2 b19)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b1 : ¬ v 1 := u14x0 (d8619 v h) (neg2 b225) b43 (neg2 b2) (neg2 b6) (neg2 b50) b198 (neg2 b23) b235 b51 (neg2 b59) b163 b5 (neg2 b19)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d8621 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 198 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b2 : v 2 := u7x0 (d8618 v h) b14 (neg2 b90) (neg2 b59) b35 b5 (neg2 b19)
  have b43 : v 43 := u8x0 (d8620 v h) (neg2 b196) b198 b67 (neg2 b59) b35 b5 (neg2 b19)
  have b68 : v 68 := u6x1 (d8587 v h) b66 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b17 : v 17 := u5x0 h.g33.c4209 b127 b163 b49 b235
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d8622 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 68 ∨ ¬ v 43 ∨ ¬ v 2 ∨ ¬ v 106 ∨ v 235 ∨ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b92 : v 92 := u12x0 (d8498 v h) b90 b27 b6 (neg2 b25) (neg2 b3) (neg2 b17) b235 b51 b89 b163 b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  exact u5x5 h.g19.c2599 b51 b73 b54 b55 (neg2 b92)

theorem d8623 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 2 ∨ v 114 ∨ ¬ v 106 ∨ v 115 ∨ v 67 ∨ v 235 ∨ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b68 : v 68 := u6x1 (d8587 v h) b66 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b17 : ¬ v 17 := u13x0 (d8622 v h) (neg2 b1) (neg2 b68) (neg2 b43) (neg2 b2) (neg2 b106) b235 b51 b55 (neg2 b59) b163 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b11 : v 11 := u4x0 (d7896 v h) b13 b5 (neg2 b68)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

end Cached8101.EightSquare
