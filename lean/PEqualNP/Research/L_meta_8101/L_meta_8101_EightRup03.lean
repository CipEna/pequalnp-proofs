import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup02

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8624 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 49 ∨ ¬ v 1 ∨ ¬ v 2 ∨ v 235 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8625 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 1 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 106 ∨ v 67 ∨ ¬ v 23 ∨ v 235 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b18 : v 18 := u7x3 (d8425 v h) (neg2 b2) (neg2 b1) (neg2 b41) (neg2 b49) b235 b127
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b68 : ¬ v 68 := u4x3 (d7896 v h) b11 b13 b5
  have b15 : v 15 := u5x4 h.g9.c893 b5 b73 b11 b13
  have b57 : v 57 := u8x2 (d8246 v h) b68 b17 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6261 b24 b127 b48 b56 b64

theorem d8626 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 225 ∨ v 43 ∨ ¬ v 2 ∨ ¬ v 91 ∨ v 67 ∨ ¬ v 23 ∨ v 235 ∨ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u12x0 (d8625 v h) (neg2 b1) (neg2 b41) (neg2 b2) (neg2 b106) b67 (neg2 b23) b235 (neg2 b59) b163 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b3 : v 3 := u11x1 (d8514 v h) (neg2 b91) b177 b43 (neg2 b225) b221 b51 b49 (neg2 b59) (neg2 b262) b105
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u3x3 h.g45.c6444 (neg2 b262) (neg2 b180) b14

theorem d8627 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 10 ∨ v 68 ∨ ¬ v 225 ∨ v 66 ∨ ¬ v 106 ∨ ¬ v 91 ∨ v 67 ∨ ¬ v 23 ∨ v 235 ∨ ¬ v 59 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b102 : ¬ v 102 := u10x1 (d8523 v h) (neg2 b106) (neg2 b225) (neg2 b17) b382 b354 b93 (neg2 b59) (neg2 b267) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b49 : ¬ v 49 := u4x2 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  exact u2x2 h.g53.c7183 (neg2 b352) b180

theorem d8628 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 197 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b43 : ¬ v 43 := u13x0 (d8623 v h) (neg2 b2) b114 (neg2 b106) b115 b67 b235 b51 b55 (neg2 b59) b163 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b1 : ¬ v 1 := u13x0 (d8626 v h) (neg2 b225) b43 (neg2 b2) (neg2 b91) b67 (neg2 b23) b235 b51 (neg2 b59) b163 b5 (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b171 : v 171 := u4x3 h.g27.c3581 (neg2 b172) b169 b170
  have b37 : v 37 := u3x2 h.g27.c3578 (neg2 b171) (neg2 b84)
  have b17 : ¬ v 17 := u14x0 (d8627 v h) (neg2 b10) b68 (neg2 b225) b66 (neg2 b106) (neg2 b91) b67 (neg2 b23) b235 (neg2 b59) b163 b127 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b19) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b21) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b12 : v 12 := u5x2 h.g10.c1135 b6 b73 b14 b76
  have b38 : v 38 := u5x2 h.g16.c1949 b35 b73 b39 (neg2 b84)
  exact u4x4 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37) (neg2 b38)

theorem d8629 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b196 : ¬ v 196 := u7x0 (d8621 v h) b198 b67 (neg2 b59) b35 b5 (neg2 b19)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b2 : ¬ v 2 := u7x0 (d8628 v h) (neg2 b197) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b47 : v 47 := u5x2 h.g43.c5855 b14 b122 b55 b63
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b43 : ¬ v 43 := u4x2 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b47)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b17 : ¬ v 17 := u4x0 h.g5.c426 (neg2 b23) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b57 : v 57 := u8x2 (d8246 v h) b68 b17 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b39 : ¬ v 39 := u4x3 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : v 153 := u5x2 h.g43.c5810 b13 b39 b55 b63
  exact u3x3 h.g45.c6439 (neg2 b262) (neg2 b153) b3

theorem d8630 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 41 ∨ ¬ v 54 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 1 ∨ v 68 ∨ v 67 ∨ ¬ v 23 ∨ v 235 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b2 : ¬ v 2 := u12x3 (d8625 v h) b17 (neg2 b1) (neg2 b41) (neg2 b106) b67 (neg2 b23) b235 (neg2 b59) b163 b5 (neg2 b19)
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b38 : v 38 := u5x1 h.g41.c5497 b11 b46 b189 b62
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b33 : ¬ v 33 := u4x0 h.g7.c649 (neg2 b38) (neg2 b49) (neg2 b54)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b34 : ¬ v 34 := u7x3 (d8403 v h) b68 b33 b66 (neg2 b18) b17 b67
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d8631 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 17 ∨ ¬ v 1 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b198 : v 198 := u6x0 (d8629 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b54 : v 54 := u5x2 h.g19.c2599 b51 b73 b55 (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b74 : v 74 := u5x2 h.g19.c2581 b51 b73 b55 (neg2 b92)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b106 : ¬ v 106 := u14x0 (d8630 v h) (neg2 b41) (neg2 b54) (neg2 b74) b17 (neg2 b1) b68 b67 (neg2 b23) b235 (neg2 b59) b163 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b38 : ¬ v 38 := u4x1 h.g7.c649 (neg2 b33) (neg2 b49) (neg2 b54)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b62 : v 62 := u5x4 h.g41.c5497 b11 b38 b46 b189
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  exact u4x4 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59) (neg2 b62)

theorem d8632 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 1 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : v 198 := u6x0 (d8629 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b74 : v 74 := u5x2 h.g19.c2581 b51 b73 b55 (neg2 b92)
  have b43 : v 43 := u8x0 (d8631 v h) b17 (neg2 b1) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b66 : v 66 := u6x0 (d8587 v h) b68 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b13 : v 13 := u7x1 (d8574 v h) (neg2 b66) (neg2 b1) b235 (neg2 b49) b163 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d8633 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 1 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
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
  have b17 : v 17 := u7x0 (d8632 v h) (neg2 b1) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b198 : v 198 := u6x0 (d8629 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b66 : v 66 := u6x0 (d8587 v h) b68 (neg2 b19) (neg2 b43) b67 (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b49 : ¬ v 49 := u7x4 (d8574 v h) (neg2 b66) b13 (neg2 b1) b235 b163 b5
  have b15 : v 15 := u4x3 (d7888 v h) (neg2 b66) b13 b5
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b153 : ¬ v 153 := u8x0 (d8504 v h) b57 b51 b49 (neg2 b59) b35 b5 (neg2 b19)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  exact u2x2 h.g55.c7415 (neg2 b380) b184

theorem d8634 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 347 ∨ v 319 ∨ v 33 ∨ ¬ v 39 ∨ v 84 ∨ v 68 ∨ v 67 ∨ v 235 ∨ v 55 ∨ v 346 ∨ v 318 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b180 : ¬ v 180 := u3x1 h.g55.c7422 (neg2 b380) b55
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b37 : v 37 := u5x1 h.g15.c1825 b33 (neg2 b82) b67 b68
  have b34 : v 34 := u3x2 h.g49.c6895 (neg2 b317) (neg2 b158)
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b37) (neg2 b39)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8635 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b198 : v 198 := u6x0 (d8629 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b17 : v 17 := u7x0 (d8632 v h) (neg2 b1) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b43 : ¬ v 43 := u7x0 (d8633 v h) (neg2 b1) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b39 : v 39 := u5x1 h.g43.c5828 b13 b47 b55 b63
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b380 : ¬ v 380 := u14x0 (d8634 v h) b347 b319 b33 (neg2 b39) b84 b68 b67 b235 b55 b346 b318 b163 b127
  have b49 : v 49 := u4x0 (d8179 v h) (neg2 b92) b380 (neg2 b225)
  have b2 : ¬ v 2 := u7x1 (d8540 v h) (neg2 b1) (neg2 b17) b235 (neg2 b49) (neg2 b158) b127
  have b66 : ¬ v 66 := u7x0 (d8574 v h) b13 (neg2 b1) b235 (neg2 b49) b163 b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b14 : v 14 := u5x0 h.g43.c5855 b122 b47 b55 b63
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : ¬ v 3 := u4x0 h.g2.c202 (neg2 b14) (neg2 b17) (neg2 b23)
  have b10 : ¬ v 10 := u4x0 h.g3.c276 (neg2 b14) (neg2 b37) (neg2 b39)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8638 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 1 ∨ v 116 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b115 : v 115 := u4x2 (d8280 v h) b1 b116 (neg2 b66)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g22.c3147 (neg2 b107) (neg2 b83) b35

theorem d8639 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 53 ∨ v 47 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 43 ∨ v 235 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : ¬ v 48 := u7x0 (d8532 v h) (neg2 b41) (neg2 b17) b235 (neg2 b49) b163 b127
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b46 : v 46 := u5x2 h.g18.c2329 b43 b45 b47 b48
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8640 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 10 ∨ ¬ v 2 ∨ ¬ v 225 ∨ v 66 ∨ v 68 ∨ ¬ v 198 ∨ v 67 ∨ ¬ v 23 ∨ v 235 ∨ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 35 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : ¬ v 43 := u6x3 (d8587 v h) b66 b68 (neg2 b19) b67 (neg2 b59)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b49 : ¬ v 49 := u9x0 (d8639 v h) (neg2 b53) b47 (neg2 b17) (neg2 b41) b43 b235 b163 b127
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b50 : v 50 := u3x2 h.g55.c7417 (neg2 b380) (neg2 b158)
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b4 : ¬ v 4 := u4x0 h.g3.c318 (neg2 b10) (neg2 b50) (neg2 b53)
  have b58 : ¬ v 58 := u4x2 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b61)
  have b64 : ¬ v 64 := u4x3 h.g4.c361 (neg2 b10) (neg2 b16) (neg2 b61)
  have b56 : ¬ v 56 := u4x3 h.g4.c333 (neg2 b10) (neg2 b16) (neg2 b53)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b24 : v 24 := u5x0 h.g44.c6243 b127 b163 b56 b64
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b3 : ¬ v 3 := u4x0 h.g2.c203 (neg2 b16) (neg2 b17) (neg2 b24)
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b70 : v 70 := u5x2 h.g20.c2824 b58 b69 b63 b72
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8641 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b198 : v 198 := u6x0 (d8629 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : ¬ v 1 := u6x0 (d8635 v h) b67 (neg2 b59) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u5x0 (d8638 v h) b1 b116 b35 b5
  have b43 : ¬ v 43 := u6x3 (d8587 v h) b66 b68 (neg2 b19) b67 (neg2 b59)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u3x2 h.g46.c6539 (neg2 b274) (neg2 b158)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b17 : ¬ v 17 := u16x0 (d8640 v h) (neg2 b10) (neg2 b2) (neg2 b225) b66 b68 (neg2 b198) b67 (neg2 b23) b235 b51 (neg2 b59) b163 b35 b127 (neg2 b19)
  have b57 : v 57 := u7x1 (d8426 v h) b68 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b19) (neg2 b21)
  have b54 : v 54 := u5x2 h.g19.c2599 b51 b73 b55 (neg2 b92)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  exact u7x7 (d7601 v h) b235 b163 b17 b127 (neg2 b58) b18 (neg2 b57)

theorem d8642 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 225 ∨ v 43 ∨ ¬ v 1 ∨ ¬ v 67 ∨ v 235 ∨ v 51 ∨ v 55 ∨ ¬ v 59 ∨ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b54 : v 54 := u5x2 h.g19.c2599 b51 b73 b55 (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b15 : v 15 := u4x3 (d7894 v h) (neg2 b67) b11 b5
  have b76 : v 76 := u4x0 (d7892 v h) (neg2 b67) b11 b5
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b75 : v 75 := u5x3 h.g18.c2269 b43 b73 b46 b48
  have b87 : ¬ v 87 := u5x3 h.g18.c2272 b43 b73 b46 b48
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b221 : v 221 := u5x1 h.g31.c3921 (neg2 b225) b222 b223 b224
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b93 : v 93 := u2x1 h.g30.c3889 (neg2 b221)
  have b57 : v 57 := u5x0 h.g20.c2797 b61 b66 b63 b68
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b58 : v 58 := u3x2 h.g25.c3465 (neg2 b154) (neg2 b93)
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d8643 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b67 : v 67 := u5x0 (d8641 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b179 : ¬ v 179 := u3x0 h.g27.c3629 (neg2 b92) b55
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b1 : v 1 := u8x2 (d8570 v h) (neg2 b67) b114 b197 b51 (neg2 b199) b35 b5
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b17 : v 17 := u12x0 (d8642 v h) (neg2 b225) b43 (neg2 b1) (neg2 b67) b235 b51 b55 (neg2 b59) b163 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b39 : v 39 := u5x1 h.g43.c5828 b13 b47 b55 b63
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d8644 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 47 ∨ ¬ v 43 ∨ v 68 ∨ v 66 ∨ v 63 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b61 : v 61 := u5x1 h.g20.c2797 b57 b66 b63 b68
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d8645 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b55 : ¬ v 55 := u5x0 (d8596 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u5x0 (d8614 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x0 (d8617 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b67 : v 67 := u5x0 (d8641 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b1 : v 1 := u8x2 (d8570 v h) (neg2 b67) b114 b197 b51 (neg2 b199) b35 b5
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b43 : v 43 := u5x0 (d8643 v h) (neg2 b59) b35 b5 (neg2 b19)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b17 : ¬ v 17 := u8x0 (d8644 v h) b47 (neg2 b43) b68 b66 b63 (neg2 b59) (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b54 : v 54 := u5x2 h.g19.c2599 b51 b73 b55 (neg2 b92)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b15 : v 15 := u4x3 (d7894 v h) (neg2 b67) b11 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b39 : v 39 := u5x1 h.g43.c5828 b13 b47 b55 b63
  have b40 : ¬ v 40 := u4x3 h.g5.c420 (neg2 b23) (neg2 b24) (neg2 b39)
  have b16 : v 16 := u5x0 h.g44.c6234 b40 b48 b56 b64
  have b32 : v 32 := u5x0 h.g45.c6396 b40 b48 b56 b64
  have b3 : ¬ v 3 := u4x2 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b16)
  have b14 : ¬ v 14 := u4x0 h.g2.c224 (neg2 b16) (neg2 b23) (neg2 b24)
  have b25 : ¬ v 25 := u4x2 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g4.c392 (neg2 b23) (neg2 b24) (neg2 b32)
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b29 : v 29 := u5x1 h.g13.c1578 b25 b66 b31 b68
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b29) (neg2 b32)

theorem d8646 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 55 ∨ ¬ v 49 ∨ v 235 ∨ ¬ v 1 ∨ ¬ v 67 ∨ v 247 ∨ ¬ v 23 ∨ v 63 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c313 (neg2 b3) (neg2 b49) (neg2 b54)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x3 (d7894 v h) (neg2 b67) b11 b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b39 : v 39 := u5x1 h.g43.c5828 b13 b47 b55 b63
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b38 : ¬ v 38 := u4x2 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g5.c420 (neg2 b23) (neg2 b24) (neg2 b39)
  have b62 : v 62 := u5x4 h.g42.c5581 b12 b38 b46 (neg2 b212)
  have b64 : v 64 := u5x4 h.g44.c6234 b16 b40 b48 b56
  exact u4x4 h.g6.c503 (neg2 b22) (neg2 b24) (neg2 b62) (neg2 b64)

theorem d8647 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 49 ∨ ¬ v 1 ∨ ¬ v 67 ∨ ¬ v 198 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 73 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b54 : ¬ v 54 := u12x0 (d8646 v h) b55 (neg2 b49) b235 (neg2 b1) (neg2 b67) b247 (neg2 b23) b63 b35 b5 (neg2 b19)
  have b51 : v 51 := u5x0 h.g19.c2599 b73 b54 b55 (neg2 b92)
  have b52 : ¬ v 52 := u8x0 (d8242 v h) (neg2 b1) (neg2 b49) (neg2 b51) (neg2 b74) b112 (neg2 b67) (neg2 b19)
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b53 : v 53 := u5x1 h.g20.c2734 b52 b54 b55 (neg2 b92)
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  exact u4x4 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51) (neg2 b53)

theorem d8648 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 198 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b55 : v 55 := u13x0 (d8647 v h) (neg2 b49) (neg2 b1) (neg2 b67) (neg2 b198) b68 (neg2 b106) (neg2 b23) b63 b73 b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d8649 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b67 : ¬ v 67 := u10x0 (d8648 v h) (neg2 b198) b68 (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b41 : v 41 := u8x3 (d7778 v h) b67 b66 (neg2 b74) b17 b68 (neg2 b43) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b42 : v 42 := u5x0 h.g17.c2228 b45 b70 b47 b72
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : ¬ v 18 := u4x0 h.g5.c428 (neg2 b19) (neg2 b42) (neg2 b43)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49) (neg2 b50)

theorem d8650 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 113 ∨ ¬ v 41 ∨ v 198 ∨ ¬ v 106 ∨ v 63 ∨ v 17 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 199 ∨ v 35 ∨ v 195 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b54 : v 54 := u5x2 h.g19.c2595 b51 b73 (neg2 b91) b76
  have b57 : ¬ v 57 := u4x2 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8651 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 198 ∨ v 68 ∨ ¬ v 106 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b41 : v 41 := u8x3 (d7778 v h) b67 b66 (neg2 b74) b17 b68 (neg2 b43) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b49 : ¬ v 49 := u12x0 (d8650 v h) b113 (neg2 b41) b198 (neg2 b106) b63 b17 (neg2 b43) b59 (neg2 b199) b35 b195
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b51 : v 51 := u6x1 (d8497 v h) (neg2 b235) b49 (neg2 b199) b35 b5
  exact u4x4 h.g5.c463 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d8652 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 2 ∨ ¬ v 153 ∨ ¬ v 158 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 290 ∨ v 275 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  exact u14x14 (d8611 v h) (neg2 b2) (neg2 b1) (neg2 b153) b375 b347 b319 b291 (neg2 b158) b374 b346 b318 b290 b35 b105

theorem d8653 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u9x0 (d8649 v h) b68 (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b67 : v 67 := u9x0 (d8651 v h) b198 b68 (neg2 b106) b63 b17 b35 b5 (neg2 b19)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b102 : ¬ v 102 := u5x0 (d7766 v h) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b235 : ¬ v 235 := u11x0 (d8652 v h) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b53 : ¬ v 53 := u4x3 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8654 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 51 ∨ v 235 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c438 (neg2 b19) (neg2 b43) (neg2 b48)
  have b56 : ¬ v 56 := u4x3 h.g8.c718 (neg2 b43) (neg2 b48) (neg2 b51)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8655 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 41 ∨ v 235 ∨ v 66 ∨ v 47 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u7x0 (d8654 v h) (neg2 b51) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b45 : v 45 := u5x1 h.g17.c2149 b41 b66 b47 b48
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b53 : ¬ v 53 := u4x3 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8656 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 235 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b68 : v 68 := u8x0 (d8653 v h) (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b41 : ¬ v 41 := u12x2 (d8650 v h) (neg2 b49) b113 b198 (neg2 b106) b63 b17 (neg2 b43) b59 (neg2 b199) b35 b195
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b54 : v 54 := u5x2 h.g19.c2595 b51 b73 (neg2 b91) b76
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  exact u4x4 (d7896 v h) b11 b13 b5 (neg2 b68)

theorem d8657 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 1 ∨ ¬ v 91 ∨ v 41 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 68 ∨ v 150 ∨ v 17 ∨ ¬ v 153 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b54 : v 54 := u5x2 h.g19.c2595 b51 b73 (neg2 b91) b76
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b75 : ¬ v 75 := u3x1 h.g25.c3444 (neg2 b151) b17
  exact u4x4 (d7890 v h) b75 b11 b5 (neg2 b68)

theorem d8658 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 14 ∨ ¬ v 49 ∨ v 47 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  exact u5x5 h.g43.c5909 b14 b39 b47 b55 b63

theorem d8659 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u8x0 (d8653 v h) (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b101 : ¬ v 101 := u9x0 (d8656 v h) b235 (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b116 : ¬ v 116 := u11x0 (d8657 v h) (neg2 b1) (neg2 b91) b41 b51 (neg2 b49) (neg2 b68) b150 b17 (neg2 b153) b5
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b13 : ¬ v 13 := u7x0 (d8658 v h) (neg2 b33) (neg2 b1) b14 (neg2 b49) b47 b63
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  exact u6x6 (d8401 v h) (neg2 b68) b214 b180 b250 b13 b249

theorem d8660 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b68 : v 68 := u8x0 (d8653 v h) (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b235 : v 235 := u8x0 (d8659 v h) (neg2 b106) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  exact u5x5 (d7766 v h) (neg2 b102) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)

theorem d8661 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 107 ∨ v 63 ∨ v 17 ∨ ¬ v 153 ∨ v 59 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 290 ∨ v 275 ∨ ¬ v 262 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : v 84 := u2x1 h.g24.c3341 (neg2 b135)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b76 : v 76 := u5x4 h.g21.c2914 b59 b73 (neg2 b94) b63
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d8663 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 66 ∨ ¬ v 49 ∨ v 235 ∨ v 47 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  exact u9x9 (d8655 v h) (neg2 b51) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)

theorem d8665 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 41 ∨ ¬ v 49 ∨ v 235 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x0 h.g5.c428 (neg2 b19) (neg2 b42) (neg2 b43)
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  exact u5x5 h.g35.c4453 b18 b127 b163 b50 b235

theorem d8666 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 66 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u7x0 (d8660 v h) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b235 : ¬ v 235 := u14x0 (d8661 v h) (neg2 b107) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b51 : ¬ v 51 := u9x0 (d8663 v h) b66 (neg2 b49) b235 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b76 : v 76 := u5x4 h.g21.c2914 b59 b73 (neg2 b94) b63
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b41 : v 41 := u5x0 h.g17.c2141 b45 b66 b67 b68
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b46 : v 46 := u5x2 h.g18.c2246 b42 b45 b47 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c436 (neg2 b19) (neg2 b43) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8667 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 241 ∨ v 2 ∨ v 235 ∨ ¬ v 107 ∨ v 47 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b51 : ¬ v 51 := u9x0 (d8663 v h) b66 (neg2 b49) b235 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b46 : v 46 := u5x2 h.g18.c2246 b42 b45 b47 b72
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b1 : ¬ v 1 := u4x0 h.g1.c117 (neg2 b11) (neg2 b41) (neg2 b46)
  exact u4x4 (d8590 v h) b1 (neg2 b153) b276 b275

theorem d8668 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 41 ∨ v 66 ∨ v 67 ∨ ¬ v 75 ∨ v 17 ∨ ¬ v 43 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8669 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u7x0 (d8660 v h) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b235 : ¬ v 235 := u14x0 (d8661 v h) (neg2 b107) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b51 : ¬ v 51 := u9x0 (d8663 v h) b66 (neg2 b49) b235 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b94 : ¬ v 94 := u8x0 (d8666 v h) b66 (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b41 : ¬ v 41 := u10x0 (d8667 v h) b241 b2 b235 (neg2 b107) b47 b17 b35 b5 (neg2 b19)
  have b68 : v 68 := u8x0 (d8668 v h) b41 b66 b67 (neg2 b75) b17 (neg2 b43) (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b55 : v 55 := u5x3 h.g43.c5855 b14 b122 b47 b63
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b18 : ¬ v 18 := u4x0 h.g5.c460 (neg2 b23) (neg2 b50) (neg2 b55)
  exact u3x3 h.g45.c6481 (neg2 b267) (neg2 b194) b18

theorem d8670 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 41 ∨ ¬ v 2 ∨ v 235 ∨ ¬ v 107 ∨ v 47 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b51 : ¬ v 51 := u9x0 (d8663 v h) b66 (neg2 b49) b235 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b68 : v 68 := u8x0 (d8668 v h) b41 b66 b67 (neg2 b75) b17 (neg2 b43) (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b50 : v 50 := u4x1 (d8328 v h) (neg2 b90) b51 b105
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b1 : ¬ v 1 := u4x0 h.g1.c141 (neg2 b2) (neg2 b49) (neg2 b50)
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d8671 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 66 ∨ ¬ v 2 ∨ v 235 ∨ ¬ v 102 ∨ v 63 ∨ v 17 ∨ v 59 ∨ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b76 : v 76 := u5x4 h.g21.c2905 b59 b73 b74 b63
  have b1 : ¬ v 1 := u4x0 h.g1.c141 (neg2 b2) (neg2 b49) (neg2 b50)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  exact u5x5 (d8638 v h) (neg2 b66) b1 b116 b35 b5

theorem d8672 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 2 ∨ v 235 ∨ ¬ v 102 ∨ ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 59 ∨ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b18 : v 18 := u11x0 (d8671 v h) (neg2 b66) (neg2 b2) b235 (neg2 b102) b63 b17 b59 b163 b35 b5
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b1 : ¬ v 1 := u7x2 (d8574 v h) (neg2 b66) b13 b235 (neg2 b49) b163 b5
  have b76 : v 76 := u4x0 (d7886 v h) (neg2 b66) b13 b5
  have b116 : v 116 := u5x2 (d8638 v h) (neg2 b66) b1 b35 b5
  exact u3x3 h.g23.c3220 (neg2 b116) (neg2 b76) b17

theorem d8673 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b106 : ¬ v 106 := u7x0 (d8660 v h) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b235 : ¬ v 235 := u14x0 (d8661 v h) (neg2 b107) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b2 : v 2 := u7x0 (d8669 v h) (neg2 b23) b63 b17 b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u11x0 (d8672 v h) (neg2 b2) b235 (neg2 b102) (neg2 b23) b63 b17 b59 b163 b35 b5
  have b51 : ¬ v 51 := u9x0 (d8663 v h) b66 (neg2 b49) b235 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b41 : v 41 := u10x1 (d8670 v h) b66 (neg2 b2) b235 (neg2 b107) b47 b17 b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b46 : v 46 := u5x2 h.g18.c2246 b42 b45 b47 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c436 (neg2 b19) (neg2 b43) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8674 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 42 ∨ v 14 ∨ v 6 ∨ v 47 ∨ v 339 ∨ v 23 ∨ v 17 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b252 : v 252 := u2x1 h.g51.c7083 (neg2 b340)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b76 : v 76 := u5x4 h.g10.c1126 b6 b73 (neg2 b70) b14
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b149 : v 149 := u5x1 h.g25.c3457 (neg2 b153) b150 b151 b152
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  have b85 : v 85 := u2x1 h.g25.c3425 (neg2 b149)
  exact u3x3 h.g32.c4077 (neg2 b249) (neg2 b85) b47

theorem d8675 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 66 ∨ ¬ v 41 ∨ v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b107 : ¬ v 107 := u9x0 (d8674 v h) b42 b14 b6 b47 b339 b23 b17 (neg2 b153)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b198 : v 198 := u12x3 (d8650 v h) (neg2 b49) b113 (neg2 b41) (neg2 b106) b63 b17 (neg2 b43) b59 (neg2 b199) b35 b195
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b45 : v 45 := u5x1 h.g17.c2228 b42 b70 b47 b72
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8676 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 6 ∨ v 63 ∨ v 17 ∨ ¬ v 153 ∨ v 59 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 290 ∨ v 275 ∨ ¬ v 262 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b107 : ¬ v 107 := u14x1 (d8661 v h) (neg2 b235) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d8677 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b235 : ¬ v 235 := u14x0 (d8676 v h) b6 b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b66 : v 66 := u9x1 (d8675 v h) b235 (neg2 b41) b47 b63 b17 b35 b5 (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : ¬ v 107 := u9x0 (d8674 v h) b42 b14 b6 b47 b339 b23 b17 (neg2 b153)
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d8678 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 66 ∨ v 41 ∨ v 47 ∨ v 23 ∨ v 17 ∨ ¬ v 43 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8679 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 235 ∨ v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b41 : ¬ v 41 := u7x0 (d8677 v h) b47 b63 b17 b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b68 : v 68 := u8x0 (d8678 v h) b66 b41 b47 b23 b17 (neg2 b43) (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b13 : v 13 := u5x1 (d8456 v h) (neg2 b68) b180 b23 b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d8680 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 235 ∨ v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u8x0 (d8679 v h) b235 b47 b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b41 : ¬ v 41 := u7x0 (d8677 v h) b47 b63 b17 b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b2 : ¬ v 2 := u10x2 (d8670 v h) b66 b41 b235 (neg2 b107) b47 b17 b35 b5 (neg2 b19)
  have b68 : v 68 := u8x0 (d8678 v h) b66 b41 b47 b23 b17 (neg2 b43) (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b6 : v 6 := u6x1 (d8516 v h) (neg2 b70) b198 b51 (neg2 b199) b5
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  exact u3x3 h.g28.c3700 (neg2 b191) (neg2 b70) b4

theorem d8681 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u7x0 (d8677 v h) b47 b63 b17 b35 b5 (neg2 b19)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b106 : ¬ v 106 := u8x0 (d8679 v h) b235 b47 b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b66 : v 66 := u8x0 (d8680 v h) b235 b47 b63 b17 b35 b5 (neg2 b19)
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b116 : v 116 := u5x2 (d8638 v h) (neg2 b66) b1 b35 b5
  have b150 : ¬ v 150 := u3x0 h.g25.c3434 (neg2 b66) b1
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : v 152 := u5x4 h.g25.c3457 (neg2 b153) b149 b150 b151
  exact u2x2 h.g25.c3449 (neg2 b152) b88

theorem d8682 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b41 : ¬ v 41 := u7x0 (d8677 v h) b47 b63 b17 b35 b5 (neg2 b19)
  have b235 : v 235 := u7x0 (d8681 v h) b47 b63 b17 b35 b5 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b107 : ¬ v 107 := u14x1 (d8661 v h) (neg2 b235) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b358 : ¬ v 358 := u3x0 h.g53.c7235 (neg2 b158) b2
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b68 : v 68 := u8x0 (d8678 v h) b66 b41 b47 b23 b17 (neg2 b43) (neg2 b19)
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b83 : ¬ v 83 := u3x1 h.g31.c3976 (neg2 b233) b35
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  exact u2x2 h.g25.c3400 (neg2 b145) b81

theorem d8683 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 66 ∨ v 41 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : v 47 := u6x0 (d8682 v h) b63 b17 b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b55)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b107 : ¬ v 107 := u14x1 (d8661 v h) (neg2 b235) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b6 : v 6 := u14x1 (d8676 v h) (neg2 b235) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b49 : v 49 := u6x2 (d8497 v h) (neg2 b235) b51 (neg2 b199) b35 b5
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b14 : ¬ v 14 := u4x1 h.g3.c297 (neg2 b6) (neg2 b43) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b68 : ¬ v 68 := u5x0 (d8456 v h) b13 b180 b23 b5
  have b67 : ¬ v 67 := u7x0 (d8615 v h) b232 b196 (neg2 b235) b51 (neg2 b199) b5
  exact u8x8 (d7778 v h) b67 b66 (neg2 b74) b41 b17 b68 (neg2 b43) (neg2 b19)

theorem d8684 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 196 ∨ ¬ v 74 ∨ v 180 ∨ v 66 ∨ v 41 ∨ v 23 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b68 : ¬ v 68 := u5x0 (d8456 v h) b13 b180 b23 b5
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b67 : v 67 := u8x0 (d7778 v h) b66 (neg2 b74) b41 b17 b68 (neg2 b43) (neg2 b19)
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3754 (neg2 b198) (neg2 b96) b59

theorem d8685 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 1 ∨ v 114 ∨ v 51 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  exact u8x8 (d8570 v h) (neg2 b67) b114 b1 b197 b51 (neg2 b199) b35 b5

theorem d8686 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 66 ∨ v 41 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b235 : ¬ v 235 := u8x0 (d8683 v h) b66 b41 b63 b17 b35 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : v 47 := u6x0 (d8682 v h) b63 b17 b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b55)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b13 : v 13 := u11x0 (d8684 v h) b196 (neg2 b74) b180 b66 b41 b23 b17 b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b67 : ¬ v 67 := u7x0 (d8685 v h) b1 b114 b51 (neg2 b199) b35 b5
  have b68 : v 68 := u8x5 (d7778 v h) b67 b66 (neg2 b74) b41 b17 (neg2 b43) (neg2 b19)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3744 (neg2 b197) (neg2 b83) b35

theorem d8687 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 41 ∨ v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b47 : v 47 := u6x0 (d8682 v h) b63 b17 b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b55)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b235 : ¬ v 235 := u8x0 (d8683 v h) b66 b41 b63 b17 b35 b5 (neg2 b19)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b106 : ¬ v 106 := u8x0 (d8686 v h) b66 b41 b63 b17 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u8x0 (d8668 v h) b41 b66 b67 (neg2 b75) b17 (neg2 b43) (neg2 b19)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b13 : v 13 := u5x1 (d8456 v h) (neg2 b68) b180 b23 b5
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b114 : v 114 := u4x2 (d8545 v h) b1 (neg2 b68) b115
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d8688 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 51 ∨ v 23 ∨ v 63 ∨ v 17 ∨ v 59 ∨ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b13 : v 13 := u4x0 (d8473 v h) (neg2 b66) b23 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b235 : ¬ v 235 := u14x0 (d8661 v h) (neg2 b107) b63 b17 (neg2 b153) b59 b374 b346 b318 b290 b275 (neg2 b262) b35 b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b116 : v 116 := u5x2 (d8638 v h) (neg2 b66) b1 b35 b5
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d8689 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b23 : ¬ v 23 := u6x0 (d8673 v h) b63 b17 b35 b5 (neg2 b19)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b47 : v 47 := u6x0 (d8682 v h) b63 b17 b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b55)
  have b66 : ¬ v 66 := u9x0 (d8688 v h) b51 b23 b63 b17 b59 b163 b35 b5
  have b41 : v 41 := u7x1 (d8687 v h) b66 b63 b17 b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b55)
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  exact u6x6 (d8497 v h) (neg2 b235) b51 b49 (neg2 b199) b35 b5

theorem d8690 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 66 ∨ v 6 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u5x0 (d8689 v h) b17 b35 b5 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  have b57 : v 57 := u4x0 (d8010 v h) (neg2 b153) b49 b17
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b51 : v 51 := u6x1 (d8497 v h) (neg2 b235) b49 (neg2 b199) b35 b5
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b76 : v 76 := u5x4 h.g10.c1126 b6 b73 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g5.c463 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d8691 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ v 6 ∨ v 59 ∨ ¬ v 158 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d8692 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c436 (neg2 b19) (neg2 b43) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d8693 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b55 : ¬ v 55 := u4x3 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d8694 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c438 (neg2 b19) (neg2 b43) (neg2 b48)
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8695 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 19 ∨ ¬ v 43 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u8x0 (d8665 v h) (neg2 b41) (neg2 b49) b235 (neg2 b43) b163 b127 (neg2 b19)
  have b46 : ¬ v 46 := u8x0 (d8692 v h) b235 (neg2 b49) (neg2 b41) (neg2 b43) b163 b127 (neg2 b19)
  have b47 : ¬ v 47 := u8x0 (d8693 v h) b235 (neg2 b49) (neg2 b41) (neg2 b43) b163 b127 (neg2 b19)
  have b48 : ¬ v 48 := u8x0 (d8694 v h) b235 (neg2 b49) (neg2 b41) (neg2 b43) b163 b127 (neg2 b19)
  have b45 : v 45 := u5x1 h.g18.c2248 b42 b46 b47 b48
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d8696 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b235 : ¬ v 235 := u8x0 (d8691 v h) b51 b6 b59 (neg2 b158) (neg2 b199) b35 b5
  exact u7x7 (d8695 v h) b235 (neg2 b49) (neg2 b41) (neg2 b19) (neg2 b43) b163 b127

theorem d8697 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b49 : ¬ v 49 := u5x0 (d8696 v h) (neg2 b41) b35 b5 (neg2 b19)
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  have b66 : v 66 := u7x1 (d8690 v h) b49 b6 b17 b35 b5 (neg2 b19)
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : ¬ v 102 := u3x0 h.g22.c3103 (neg2 b66) b2
  exact u2x2 (d7933 v h) b101 b102

theorem d8698 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x0 (d8689 v h) b17 b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : v 235 := u5x4 h.g33.c4209 b17 b127 b163 b49
  have b57 : v 57 := u4x0 (d8010 v h) (neg2 b153) b49 b17
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b2 : ¬ v 2 := u11x1 (d8652 v h) (neg2 b235) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b51 : v 51 := u6x1 (d8497 v h) (neg2 b235) b49 (neg2 b199) b35 b5
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b1 : v 1 := u4x0 (d8590 v h) (neg2 b153) b276 b275
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b6 : v 6 := u7x2 (d8690 v h) b49 b66 b17 b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u8x8 (d8148 v h) b68 (neg2 b6) (neg2 b70) b66 b67 (neg2 b53) (neg2 b51) (neg2 b19)

theorem d8699 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ v 66 ∨ v 41 ∨ v 17 ∨ ¬ v 43 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d8702 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 153 ∨ v 356 ∨ v 328 ∨ v 384 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8703 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b21 : v 21 := u5x0 h.g40.c5268 b127 b163 b53 b61
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b122 : v 122 := u5x1 h.g40.c5205 b10 b45 b53 b61
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b235 : ¬ v 235 := u11x0 (d8652 v h) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d8704 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 13 ∨ ¬ v 1 ∨ ¬ v 49 ∨ v 73 ∨ ¬ v 153 ∨ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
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
  have b235 : ¬ v 235 := u11x0 (d8652 v h) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b15 : v 15 := u5x4 h.g9.c893 b5 b73 b11 b13
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8705 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b63 : v 63 := u5x0 (d8689 v h) b17 b35 b5 (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b49 : v 49 := u5x0 (d8698 v h) b17 b35 b5 (neg2 b19)
  have b55 : ¬ v 55 := u4x1 h.g9.c762 (neg2 b49) (neg2 b57) (neg2 b63)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b9 : ¬ v 9 := u6x0 (d8703 v h) (neg2 b1) (neg2 b49) b35 b5 (neg2 b19)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u9x0 (d8704 v h) b13 (neg2 b1) (neg2 b49) b73 (neg2 b153) b163 b35 b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b47 : v 47 := u5x2 h.g43.c5853 b14 b122 b55 b230
  exact u4x4 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43) (neg2 b47)

theorem d8706 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 47 ∨ ¬ v 276 ∨ v 14 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  exact u5x5 h.g43.c5853 b14 b122 b47 b55 b230

theorem d8708 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 252 ∨ v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b63 : v 63 := u5x0 (d8689 v h) b17 b35 b5 (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b1 : ¬ v 1 := u5x0 (d8705 v h) b17 b35 b5 (neg2 b19)
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b49 : v 49 := u5x0 (d8698 v h) b17 b35 b5 (neg2 b19)
  have b55 : ¬ v 55 := u4x1 h.g9.c762 (neg2 b49) (neg2 b57) (neg2 b63)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b2 : v 2 := u5x0 (d8706 v h) b47 (neg2 b276) b14 b55
  have b41 : ¬ v 41 := u5x0 (d8697 v h) b17 b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u10x4 (d8670 v h) b66 b41 (neg2 b2) b235 b47 b17 b35 b5 (neg2 b19)
  have b68 : v 68 := u7x0 (d8699 v h) b67 b66 b41 b17 (neg2 b43) (neg2 b19)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : v 114 := u4x2 (d8545 v h) b1 (neg2 b68) b115
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d8709 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 1 ∨ v 41 ∨ v 17 ∨ ¬ v 153 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b116 : v 116 := u5x2 (d8638 v h) (neg2 b66) b1 b35 b5
  have b150 : ¬ v 150 := u3x0 h.g25.c3434 (neg2 b66) b1
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  exact u5x5 h.g25.c3457 (neg2 b153) b149 b150 b151 b152

theorem d8710 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b63 : v 63 := u5x0 (d8689 v h) b17 b35 b5 (neg2 b19)
  have b41 : ¬ v 41 := u5x0 (d8697 v h) b17 b35 b5 (neg2 b19)
  have b49 : v 49 := u5x0 (d8698 v h) b17 b35 b5 (neg2 b19)
  have b55 : ¬ v 55 := u4x1 h.g9.c762 (neg2 b49) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b1 : ¬ v 1 := u5x0 (d8705 v h) b17 b35 b5 (neg2 b19)
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b2 : v 2 := u5x0 (d8706 v h) b47 (neg2 b276) b14 b55
  have b66 : ¬ v 66 := u7x0 (d8709 v h) b1 b41 b17 (neg2 b153) b35 b5
  have b107 : ¬ v 107 := u10x4 (d8670 v h) b66 b41 (neg2 b2) b235 b47 b17 b35 b5 (neg2 b19)
  have b252 : v 252 := u6x1 (d8708 v h) b66 b17 b35 b5 (neg2 b19)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b144 : ¬ v 144 := u5x1 h.g43.c5881 b14 b47 b55 (neg2 b252)
  have b122 : v 122 := u5x1 h.g43.c5854 b14 b47 b55 (neg2 b252)
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8711 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 72 ∨ ¬ v 251 ∨ ¬ v 13 ∨ ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b251 : v 251 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u3x2 h.g32.c4042 (neg2 b243) (neg2 b84)
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b39 : v 39 := u3x2 h.g33.c4092 (neg2 b251) (neg2 b84)
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b18 : v 18 := u5x0 h.g12.c1418 b21 (neg2 b74) b71 b72
  have b55 : ¬ v 55 := u4x3 h.g7.c668 (neg2 b37) (neg2 b39) (neg2 b53)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d8712 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 122 ∨ ¬ v 252 ∨ ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b72 : ¬ v 72 := u3x1 h.g32.c4089 (neg2 b251) b14
  have b47 : v 47 := u10x0 (d8711 v h) b72 (neg2 b251) (neg2 b13) (neg2 b106) b66 b1 b35 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b55 : v 55 := u5x3 h.g43.c5917 b23 b127 b163 (neg2 b252)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d8713 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 252 ∨ ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b14 : v 14 := u9x0 (d8712 v h) (neg2 b122) (neg2 b252) (neg2 b106) b66 b1 b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8714 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 13 ∨ ¬ v 252 ∨ ¬ v 101 ∨ v 250 ∨ v 235 ∨ ¬ v 17 ∨ ¬ v 57 ∨ v 384 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b56 : ¬ v 56 := u4x3 h.g2.c168 (neg2 b13) (neg2 b15) (neg2 b55)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d8715 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b122 : ¬ v 122 := u8x0 (d8713 v h) (neg2 b252) (neg2 b106) b66 b1 b35 b5 (neg2 b19)
  have b55 : ¬ v 55 := u11x0 (d8714 v h) (neg2 b13) (neg2 b252) (neg2 b101) b250 b235 (neg2 b17) (neg2 b57) b384 b163 b127
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u5x5 h.g43.c5855 b14 b122 b47 b55 b63

theorem d8716 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 252 ∨ v 241 ∨ ¬ v 106 ∨ v 66 ∨ v 235 ∨ ¬ v 244 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 43 ∨ v 356 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b144 : ¬ v 144 := u5x1 h.g43.c5882 b14 b47 b55 b63
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b96 : ¬ v 96 := u3x1 h.g30.c3862 (neg2 b215) b63
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  exact u2x2 h.g32.c4037 (neg2 b243) b96

theorem d8717 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 55 ∨ v 353 ∨ v 347 ∨ v 114 ∨ ¬ v 106 ∨ v 113 ∨ ¬ v 17 ∨ ¬ v 153 ∨ v 346 ∨ ¬ v 262 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b51 : ¬ v 51 := u4x2 h.g5.c465 (neg2 b19) (neg2 b23) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b49 : ¬ v 49 := u4x2 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b55)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d8718 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 23 ∨ v 67 ∨ v 252 ∨ ¬ v 69 ∨ v 142 ∨ v 114 ∨ ¬ v 74 ∨ v 66 ∨ ¬ v 244 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 43 ∨ v 346 ∨ ¬ v 267 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b144 : v 144 := u4x0 h.g42.c5747 b180 b216 b252
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b309 : ¬ v 309 := u3x0 h.g49.c6833 (neg2 b144) b23
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b76 : ¬ v 76 := u3x1 h.g25.c3394 (neg2 b143) b23
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b12 : v 12 := u5x2 h.g11.c1162 b6 (neg2 b69) b14 b76
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d8719 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 91 ∨ v 49 ∨ v 67 ∨ v 114 ∨ ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 41 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b51 : ¬ v 51 := u4x2 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b53)
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  exact u3x3 h.g22.c3141 (neg2 b106) (neg2 b90) b51

theorem d8720 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b330 : ¬ v 330 := u3x0 h.g50.c7002 (neg2 b153) b1
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b252 : ¬ v 252 := u7x0 (d8715 v h) (neg2 b106) b66 b1 b35 b5 (neg2 b19)
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b55 : v 55 := u15x0 (d8716 v h) b252 b241 (neg2 b106) b66 b235 (neg2 b244) (neg2 b17) (neg2 b57) (neg2 b3) (neg2 b43) b356 b163 b127 (neg2 b19)
  have b23 : ¬ v 23 := u12x0 (d8717 v h) (neg2 b55) b353 b347 b114 (neg2 b106) b113 (neg2 b17) (neg2 b153) b346 (neg2 b262) (neg2 b19)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b14 : v 14 := u17x0 (d8718 v h) b23 b67 b252 (neg2 b69) b142 b114 (neg2 b74) b66 (neg2 b244) b1 (neg2 b17) (neg2 b3) (neg2 b43) b346 (neg2 b267) (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b49 : ¬ v 49 := u4x2 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b55)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b115 : v 115 := u10x0 (d8719 v h) b91 b49 b67 b114 (neg2 b106) b66 b1 b41 (neg2 b43)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b345 : v 345 := u4x1 h.g52.c7149 (neg2 b83) b346 b347
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b33 : v 33 := u3x2 h.g52.c7126 (neg2 b345) (neg2 b153)
  have b34 : v 34 := u3x2 h.g52.c7127 (neg2 b345) (neg2 b158)
  have b179 : v 179 := u4x3 h.g27.c3631 (neg2 b180) b177 b178
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b76 : ¬ v 76 := u3x1 h.g27.c3626 (neg2 b179) b23
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d8721 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ v 49 ∨ v 115 ∨ ¬ v 70 ∨ v 67 ∨ v 66 ∨ v 1 ∨ v 6 ∨ v 41 ∨ ¬ v 43 ∨ ¬ v 199 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b51 : ¬ v 51 := u4x2 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b53)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  exact u6x6 (d8516 v h) (neg2 b70) b6 b198 b51 (neg2 b199) b5

theorem d8724 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 55 ∨ v 66 ∨ v 235 ∨ v 41 ∨ ¬ v 43 ∨ v 163 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u9x4 (d8655 v h) (neg2 b51) b41 b235 b66 (neg2 b43) b163 b127 (neg2 b19)
  exact u4x4 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b51) (neg2 b55)

theorem d8725 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u6x0 (d8720 v h) b66 b1 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b49 : ¬ v 49 := u9x4 (d8538 v h) (neg2 b3) (neg2 b70) (neg2 b17) b235 (neg2 b55) b163 b127 (neg2 b19)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b114 : v 114 := u13x0 (d8721 v h) b49 b115 (neg2 b70) b67 b66 b1 b6 b41 (neg2 b43) (neg2 b199) b35 b5
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b90 : ¬ v 90 := u3x1 h.g23.c3207 (neg2 b114) b49
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b51 : ¬ v 51 := u9x0 (d8724 v h) (neg2 b55) b66 b235 b41 (neg2 b43) b163 b127 (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  have b94 : v 94 := u2x1 h.g32.c4021 (neg2 b241)
  have b37 : v 37 := u3x2 h.g32.c4026 (neg2 b241) (neg2 b82)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d8726 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u6x0 (d8720 v h) b66 b1 b35 b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b55 : ¬ v 55 := u6x0 (d8725 v h) b66 b1 b35 b5 (neg2 b19)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b51 : ¬ v 51 := u9x0 (d8655 v h) b41 b235 b66 b47 (neg2 b43) b163 b127 (neg2 b19)
  have b39 : v 39 := u5x1 h.g43.c5909 b14 b47 b55 b63
  have b122 : v 122 := u5x1 h.g43.c5855 b14 b47 b55 b63
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b10 : v 10 := u3x2 h.g32.c4023 (neg2 b241) (neg2 b70)
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d8727 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u5x0 (d8726 v h) b1 b35 b5 (neg2 b19)
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b116 : v 116 := u5x2 (d8638 v h) (neg2 b66) b1 b35 b5
  have b150 : ¬ v 150 := u3x0 h.g25.c3434 (neg2 b66) b1
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u3x3 h.g25.c3447 (neg2 b151) (neg2 b91) b49

theorem d8728 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 1 ∨ v 154 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 59 ∨ ¬ v 158 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b13 : v 13 := u4x2 (d7886 v h) b76 (neg2 b66) b5
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  exact u5x5 h.g21.c2932 b59 (neg2 b93) b74 b63 b76

theorem d8729 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 93 ∨ v 155 ∨ v 63 ∨ ¬ v 107 ∨ v 154 ∨ v 59 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : v 76 := u5x4 h.g21.c2932 b59 (neg2 b93) b74 b63
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3485 (neg2 b157) (neg2 b76) b18

theorem d8730 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 155 ∨ v 63 ∨ v 134 ∨ v 71 ∨ ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 1 ∨ v 154 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 300 ∨ v 59 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b18 : v 18 := u8x0 (d8729 v h) (neg2 b93) b155 b63 (neg2 b107) b154 b59 (neg2 b158)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b72 : ¬ v 72 := u3x1 h.g24.c3343 (neg2 b135) b10
  have b62 : v 62 := u5x2 h.g20.c2869 b58 (neg2 b93) b63 b72
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d8731 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 63 ∨ v 96 ∨ v 134 ∨ v 71 ∨ ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 1 ∨ v 154 ∨ v 307 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 300 ∨ v 59 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b93 : ¬ v 93 := u15x0 (d8730 v h) b155 b63 b134 b71 (neg2 b107) (neg2 b70) (neg2 b1) b154 (neg2 b17) (neg2 b57) (neg2 b3) b300 b59 (neg2 b158)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b73 : v 73 := u5x1 h.g21.c2914 b59 (neg2 b94) b63 b76
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d8732 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 235 ∨ v 96 ∨ v 134 ∨ v 71 ∨ ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 1 ∨ v 154 ∨ v 307 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 59 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : v 4 := u16x0 (d8731 v h) b63 b96 b134 b71 (neg2 b107) (neg2 b70) (neg2 b1) b154 b307 (neg2 b17) (neg2 b57) (neg2 b3) b300 b59 (neg2 b158)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b2 : ¬ v 2 := u4x1 h.g0.c1 (neg2 b1) (neg2 b3) (neg2 b4)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b64 : v 64 := u5x4 h.g21.c2934 b59 (neg2 b93) b74 b63
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b155 : v 155 := u8x2 (d8729 v h) b18 (neg2 b93) b63 (neg2 b107) b154 b59 (neg2 b158)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  exact u4x4 h.g8.c713 (neg2 b42) (neg2 b48) (neg2 b50) (neg2 b56)

theorem d8733 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 134 ∨ v 71 ∨ ¬ v 107 ∨ v 232 ∨ ¬ v 70 ∨ ¬ v 1 ∨ v 154 ∨ v 307 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 59 ∨ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b63 : v 63 := u16x0 (d8732 v h) b235 b96 b134 b71 (neg2 b107) (neg2 b70) (neg2 b1) b154 b307 (neg2 b17) (neg2 b57) (neg2 b3) b59 b163 b127
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d8734 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 49 ∨ ¬ v 51 ∨ v 67 ∨ v 66 ∨ v 41 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51) (neg2 b53)

theorem d8735 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 51 ∨ ¬ v 19 ∨ v 41 ∨ v 66 ∨ ¬ v 43 ∨ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u9x4 (d8655 v h) (neg2 b51) b41 b235 b66 (neg2 b43) b163 b127 (neg2 b19)
  have b55 : ¬ v 55 := u9x1 (d8724 v h) (neg2 b51) b66 b235 b41 (neg2 b43) b163 b127 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d8736 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b1 : v 1 := u4x0 (d8727 v h) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u9x0 (d8728 v h) (neg2 b1) b154 (neg2 b17) (neg2 b57) (neg2 b3) b59 (neg2 b158) b5
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b96 : v 96 := u15x0 (d8733 v h) b134 b71 (neg2 b107) b232 (neg2 b70) (neg2 b1) b154 b307 (neg2 b17) (neg2 b57) (neg2 b3) b59 b163 b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b68 : v 68 := u7x0 (d8734 v h) b49 (neg2 b51) b67 b66 b41 (neg2 b43)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u8x8 (d8735 v h) b235 (neg2 b51) (neg2 b19) b41 b66 (neg2 b43) b163 b127

theorem d8737 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 253 ∨ v 254 ∨ v 114 ∨ v 49 ∨ v 373 ∨ v 113 ∨ v 59 ∨ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  exact u4x4 h.g55.c7381 (neg2 b84) b373 b374 b375

theorem d8738 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b163 : ¬ v 163 := u4x0 (d8469 v h) b35 b5 (neg2 b19)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x0 (d8645 v h) b35 b5 (neg2 b19)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b17 : v 17 := u4x0 (d8710 v h) b35 b5 (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b1 : v 1 := u4x0 (d8727 v h) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u9x0 (d8728 v h) (neg2 b1) b154 (neg2 b17) (neg2 b57) (neg2 b3) b59 (neg2 b158) b5
  have b70 : ¬ v 70 := u4x0 (d8736 v h) b35 b5 (neg2 b19)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b235 : ¬ v 235 := u11x0 (d8652 v h) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b373 : ¬ v 373 := u5x0 (d8608 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b345 : ¬ v 345 := u5x0 (d8610 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b51 : ¬ v 51 := u8x1 (d8735 v h) b235 (neg2 b19) b41 b66 (neg2 b43) b163 b127
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : ¬ v 197 := u9x0 (d8737 v h) b253 b254 b114 b49 b373 b113 b59 b374
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d8744 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 66 ∨ v 67 ∨ v 68 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d8745 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 67 ∨ ¬ v 102 ∨ v 68 ∨ ¬ v 199 ∨ ¬ v 17 ∨ v 59 ∨ ¬ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b43 : ¬ v 43 := u7x0 (d8744 v h) b66 b67 b68 (neg2 b17) (neg2 b35) (neg2 b19)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8746 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b2 : v 2 := u9x0 (d8745 v h) b67 (neg2 b102) b68 (neg2 b199) (neg2 b17) b59 (neg2 b35) (neg2 b19)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b9 : ¬ v 9 := u4x1 h.g2.c178 (neg2 b2) (neg2 b58) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b66 : v 66 := u5x2 h.g19.c2466 b49 b53 b67 b68
  have b54 : v 54 := u5x2 h.g19.c2484 b49 b53 b67 b68
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b241 : ¬ v 241 := u3x0 h.g32.c4022 (neg2 b66) b9
  have b11 : ¬ v 11 := u4x1 h.g1.c151 (neg2 b2) (neg2 b50) (neg2 b54)
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b274 : ¬ v 274 := u3x0 h.g46.c6542 (neg2 b176) b11
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d8747 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 194 ∨ ¬ v 50 ∨ ¬ v 2 ∨ v 94 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 198 ∨ v 300 ∨ ¬ v 1 ∨ v 33 ∨ ¬ v 17 ∨ v 59 ∨ ¬ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b154 : ¬ v 154 := u3x0 h.g25.c3465 (neg2 b93) b58
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b122 : ¬ v 122 := u3x1 h.g48.c6738 (neg2 b298) b58
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b66 : v 66 := u5x2 h.g19.c2466 b49 b53 b67 b68
  have b163 : v 163 := u5x2 h.g40.c5268 b21 b127 b53 b61
  have b135 : ¬ v 135 := u3x0 h.g24.c3347 (neg2 b92) b53
  have b3 : ¬ v 3 := u9x5 (d8728 v h) (neg2 b66) (neg2 b1) b154 (neg2 b17) (neg2 b57) b59 (neg2 b158) b5
  have b6 : v 6 := u5x0 h.g36.c4702 b122 (neg2 b163) b194 b59
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b82 : v 82 := u2x1 h.g24.c3325 (neg2 b133)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g15.c1825 b33 b37 (neg2 b82) b67 b68

theorem d8748 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 154 ∨ v 70 ∨ v 72 ∨ v 4 ∨ v 155 ∨ v 66 ∨ v 18 ∨ ¬ v 158 ∨ v 68 ∨ ¬ v 198 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b43 : ¬ v 43 := u7x0 (d8744 v h) b66 b67 b68 (neg2 b17) (neg2 b35) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d8749 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 154 ∨ v 226 ∨ v 70 ∨ v 4 ∨ ¬ v 3 ∨ v 155 ∨ v 194 ∨ v 18 ∨ v 227 ∨ ¬ v 158 ∨ v 229 ∨ ¬ v 198 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b23 : v 23 := u5x3 h.g12.c1415 b18 b21 b70 b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b47 : v 47 := u5x2 h.g43.c5901 b14 b39 b194 b230
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : ¬ v 43 := u4x2 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b47)
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d8750 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : ¬ v 94 := u11x0 (d8746 v h) (neg2 b158) b49 (neg2 b198) b235 (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b107 : ¬ v 107 := u15x0 (d8747 v h) b194 (neg2 b50) (neg2 b2) b94 (neg2 b158) b49 (neg2 b198) b300 (neg2 b1) b33 (neg2 b17) b59 (neg2 b35) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b67 : v 67 := u14x0 (d8748 v h) b154 b70 b72 b4 b155 b66 b18 (neg2 b158) b68 (neg2 b198) (neg2 b17) (neg2 b35) (neg2 b19)
  have b21 : v 21 := u16x0 (d8749 v h) b154 b226 b70 b4 (neg2 b3) b155 b194 b18 b227 (neg2 b158) b229 (neg2 b198) (neg2 b17) (neg2 b35) (neg2 b19)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u2x2 h.g46.c6586 (neg2 b280) b244

theorem d8751 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 49 ∨ ¬ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b94 : ¬ v 94 := u11x0 (d8746 v h) (neg2 b158) b49 (neg2 b198) b235 (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b2 : ¬ v 2 := u11x0 (d8750 v h) (neg2 b158) b49 (neg2 b198) b235 (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : v 67 := u9x1 (d8745 v h) b2 (neg2 b102) b68 (neg2 b199) (neg2 b17) b59 (neg2 b35) (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d8752 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 276 ∨ v 305 ∨ v 72 ∨ v 307 ∨ v 306 ∨ v 18 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g12.c1427 b18 b21 b22 b71 b72

theorem d8753 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 198 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b70 : ¬ v 70 := u12x0 (d8752 v h) (neg2 b276) b305 b72 b307 b306 b18 b6 (neg2 b3) (neg2 b1) (neg2 b17) b105
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d8754 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b262 : v 262 := u8x0 (d8753 v h) (neg2 b198) (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b49 : v 49 := u10x1 (d8751 v h) (neg2 b158) (neg2 b198) b235 (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  have b2 : ¬ v 2 := u7x1 (d8540 v h) (neg2 b1) (neg2 b17) b235 (neg2 b49) (neg2 b158) b127
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : v 67 := u9x1 (d8745 v h) b2 (neg2 b102) b68 (neg2 b199) (neg2 b17) b59 (neg2 b35) (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d8755 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 106 ∨ ¬ v 102 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  exact u5x5 (d7766 v h) (neg2 b102) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)

theorem d8760 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 66 ∨ v 67 ∨ v 3 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d8761 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 43 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b163 : ¬ v 163 := u6x4 (d8405 v h) (neg2 b68) (neg2 b199) b43 b51 b5
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d8762 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 43 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 235 ∨ ¬ v 1 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d8763 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b51 : v 51 := u13x0 (d8761 v h) b43 b3 (neg2 b6) (neg2 b2) b198 b235 (neg2 b199) (neg2 b1) b33 (neg2 b17) (neg2 b35) b5
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  have b196 : ¬ v 196 := u11x0 (d8762 v h) b43 b3 (neg2 b6) (neg2 b2) b235 (neg2 b1) b33 (neg2 b17) (neg2 b35) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b248 : ¬ v 248 := u5x4 h.g41.c5484 b11 b38 b153 b54
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d8764 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 154 ∨ v 156 ∨ ¬ v 107 ∨ v 114 ∨ ¬ v 50 ∨ v 49 ∨ ¬ v 70 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 113 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d8765 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 2 ∨ v 198 ∨ v 235 ∨ ¬ v 199 ∨ ¬ v 1 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b43 : v 43 := u10x0 (d8763 v h) (neg2 b6) (neg2 b2) b198 b235 (neg2 b199) (neg2 b1) (neg2 b17) b5 (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b230 : v 230 := u5x4 h.g33.c4200 b3 b33 b41 b49
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b91 : ¬ v 91 := u12x0 (d8764 v h) b154 b156 (neg2 b107) b114 (neg2 b50) b49 (neg2 b70) (neg2 b158) (neg2 b6) b113 (neg2 b35)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b163 : v 163 := u5x2 h.g43.c5916 b23 b127 b55 b235
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d8773 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b58 : v 58 := u3x2 h.g55.c7434 (neg2 b382) (neg2 b122)
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d8775 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b354 : v 354 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b58 : v 58 := u3x2 h.g53.c7202 (neg2 b354) (neg2 b122)
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d8776 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 58 ∨ v 59 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b355 : v 355 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b163 : ¬ v 163 := u3x1 h.g53.c7211 (neg2 b355) b59
  have b158 : ¬ v 158 := u3x1 h.g53.c7210 (neg2 b355) b58
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u2x2 (d7541 v h) (neg2 b267) b262

theorem d8779 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 27 ∨ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : ¬ v 235 := u5x4 h.g38.c4851 b27 b35 b43 b51
  exact u5x5 h.g35.c4525 b18 b34 b42 b50 b235

theorem d8780 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 44 ∨ v 43 ∨ v 42 ∨ v 36 ∨ v 34 ∨ v 35 ∨ v 26 ∨ v 27 ∨ v 20 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  exact u5x5 h.g39.c5092 b20 b36 b44 (neg2 b204) (neg2 b240)

theorem d8782 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 61 ∨ v 42 ∨ ¬ v 235 ∨ v 50 ∨ v 36 ∨ v 37 ∨ v 34 ∨ v 35 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b44 : v 44 := u11x1 (d8780 v h) b50 b43 b42 b36 b34 b35 b26 b27 b20 b18
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  exact u5x5 h.g41.c5334 b21 b37 b45 b199 b61

theorem d8783 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 235 ∨ v 50 ∨ v 36 ∨ v 37 ∨ v 34 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b43 : v 43 := u16x0 (d8782 v h) b61 b42 (neg2 b235) b50 b36 b37 b34 b35 b26 b27 b21 b20 b18 (neg2 b9) (neg2 b7)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b204 : v 204 := u5x3 h.g41.c5415 b29 b37 b45 b61
  exact u5x5 h.g39.c5092 b20 b36 b44 (neg2 b204) (neg2 b240)

theorem d8784 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 50 ∨ ¬ v 2 ∨ v 36 ∨ v 37 ∨ v 34 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b42 : v 42 := u17x0 (d8783 v h) (neg2 b235) b50 b36 b37 b34 b35 b29 b26 b27 b21 b20 b18 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b51 : v 51 := u5x3 h.g38.c4851 b27 b35 b43 (neg2 b235)
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b240 : ¬ v 240 := u5x4 h.g39.c5092 b20 b36 b44 (neg2 b204)
  exact u5x5 h.g41.c5419 b29 b37 b45 b53 b240

theorem d8785 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 37 ∨ v 34 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b235 : ¬ v 235 := u16x0 (d8784 v h) b50 (neg2 b2) b36 b37 b34 b35 b29 b26 b27 b21 b20 b18 (neg2 b9) (neg2 b7) (neg2 b5)
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d8786 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 53 ∨ v 52 ∨ v 51 ∨ v 36 ∨ v 37 ∨ v 35 ∨ v 29 ∨ v 27 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : v 43 := u5x2 h.g38.c4851 b27 b35 b51 (neg2 b235)
  have b163 : ¬ v 163 := u5x2 h.g38.c4842 b27 b35 b51 (neg2 b235)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b240 : ¬ v 240 := u5x4 h.g39.c5077 b20 b36 b163 b52
  exact u5x5 h.g41.c5419 b29 b37 b45 b53 b240

theorem d8787 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 37 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 34 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b50 : v 50 := u15x0 (d8785 v h) b36 (neg2 b2) (neg2 b5) b37 b34 b35 b29 b26 b27 b21 b20 b18 (neg2 b9) (neg2 b7)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b235 : ¬ v 235 := u12x0 (d8786 v h) b53 b52 b51 b36 b37 b35 b29 b27 b20 (neg2 b9) (neg2 b5)
  have b44 : v 44 := u5x2 h.g39.c5094 b20 b36 b52 b235
  have b45 : v 45 := u5x2 h.g41.c5338 b21 b37 b53 b235
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d8788 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  exact u14x14 (d8787 v h) b36 b37 (neg2 b2) (neg2 b5) (neg2 b7) b34 b35 b29 b26 b27 b21 b20 b18 (neg2 b9)

theorem d8789 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 36 ∨ ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ v 81 ∨ v 26 ∨ v 27 ∨ v 20 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b163 : v 163 := u5x2 h.g39.c5071 b20 b36 b199 (neg2 b240)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8790 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 36 ∨ ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ v 26 ∨ v 27 ∨ v 20 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b42 : v 42 := u11x3 (d8780 v h) b50 b44 b43 b36 b34 b35 b26 b27 b20 b18
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8791 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : ¬ v 33 := u8x0 (d8788 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b44 : ¬ v 44 := u13x0 (d8789 v h) b36 (neg2 b235) b50 b34 b35 b81 b26 b27 b20 (neg2 b7) (neg2 b5) (neg2 b2)
  have b43 : v 43 := u13x0 (d8790 v h) b44 b36 (neg2 b235) b50 b34 b35 b26 b27 b20 b18 (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b230 : ¬ v 230 := u5x4 h.g35.c4526 b18 b34 b42 b50
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b52 : v 52 := u5x3 h.g39.c5095 b20 b36 b44 (neg2 b240)
  have b204 : ¬ v 204 := u5x3 h.g39.c5092 b20 b36 b44 (neg2 b240)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b168 : v 168 := u5x2 h.g38.c4828 b27 b35 b204 b59
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b262 : ¬ v 262 := u3x0 h.g45.c6441 (neg2 b168) b8
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b132 : v 132 := u5x1 h.g41.c5361 b29 b45 b204 b61
  exact u3x3 h.g45.c6433 (neg2 b261) (neg2 b132) b8

theorem d8792 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 37 ∨ ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ v 27 ∨ v 21 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58) (neg2 b61)

theorem d8793 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 343 ∨ v 315 ∨ v 287 ∨ v 371 ∨ v 52 ∨ v 199 ∨ v 44 ∨ v 37 ∨ v 344 ∨ v 316 ∨ v 288 ∨ v 372 ∨ v 50 ∨ v 34 ∨ v 26 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b127 : v 127 := u5x1 h.g39.c5035 b20 b44 b199 (neg2 b240)
  have b163 : v 163 := u5x2 h.g40.c5316 b21 b37 b199 b61
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u5x5 h.g20.c2655 b52 b77 b78 b79 b80

theorem d8794 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b36 : v 36 := u12x0 (d8791 v h) (neg2 b235) b50 b34 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b44 : ¬ v 44 := u13x0 (d8792 v h) b37 (neg2 b235) b50 b34 b35 b27 b21 b18 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2)
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b51 : v 51 := u5x3 h.g38.c4851 b27 b35 b43 (neg2 b235)
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b42 : v 42 := u22x0 (d8793 v h) b343 b315 b287 b371 b52 b199 b44 b37 b344 b316 b288 b372 b50 b34 b26 b27 b21 b20 b18 (neg2 b9) (neg2 b2)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8795 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 50 ∨ v 34 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b36 : v 36 := u12x0 (d8791 v h) (neg2 b235) b50 b34 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b44 : ¬ v 44 := u13x0 (d8792 v h) b37 (neg2 b235) b50 b34 b35 b27 b21 b18 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2)
  have b43 : v 43 := u12x0 (d8794 v h) (neg2 b235) b50 b34 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b204 : v 204 := u5x3 h.g41.c5415 b29 b37 b45 b61
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8796 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 34 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b235 : ¬ v 235 := u11x0 (d8795 v h) b50 b34 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u5x2 h.g35.c4507 b18 b34 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d8797 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 52 ∨ v 51 ∨ v 35 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : v 168 := u5x2 h.g38.c4833 b27 b35 b51 (neg2 b235)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8798 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 199 ∨ v 235 ∨ v 53 ∨ v 51 ∨ v 35 ∨ v 27 ∨ v 21 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b45 : v 45 := u5x2 h.g41.c5338 b21 b37 b53 b235
  have b163 : v 163 := u5x2 h.g41.c5320 b21 b37 b53 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  have b240 : v 240 := u5x4 h.g38.c4841 b27 b35 (neg2 b163) b51
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8799 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 52 ∨ v 51 ∨ v 35 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b240 : v 240 := u5x4 h.g38.c4841 b27 b35 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8800 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 35 ∨ v 27 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b235 : ¬ v 235 := u9x0 (d8797 v h) b379 b351 b323 b89 b52 b51 b35 b27
  have b163 : ¬ v 163 := u9x0 (d8799 v h) b379 b351 b323 b89 b52 b51 b35 b27
  have b37 : v 37 := u5x1 h.g41.c5320 b21 b163 b53 b235
  have b36 : v 36 := u5x1 h.g39.c5076 b20 b163 b52 b235
  exact u4x4 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36) (neg2 b37)

theorem d8801 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 42 ∨ ¬ v 235 ∨ v 36 ∨ v 37 ∨ v 50 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b51 : v 51 := u5x3 h.g38.c4851 b27 b35 b43 (neg2 b235)
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b240 : ¬ v 240 := u5x4 h.g39.c5092 b20 b36 b44 (neg2 b204)
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b168 : v 168 := u5x2 h.g41.c5401 b29 b37 b53 b240
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d8802 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 45 ∨ v 44 ∨ v 36 ∨ v 37 ∨ v 29 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  exact u5x5 h.g41.c5419 b29 b37 b45 b53 b240

theorem d8803 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 266 ∨ v 45 ∨ v 42 ∨ v 37 ∨ v 50 ∨ v 29 ∨ v 26 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b204 : v 204 := u5x3 h.g41.c5413 b29 b37 b45 b240
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d8804 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 42 ∨ ¬ v 235 ∨ v 36 ∨ v 37 ∨ v 50 ∨ v 35 ∨ v 81 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b43 : v 43 := u14x0 (d8801 v h) b44 b42 (neg2 b235) b36 b37 b50 b35 b29 b26 b27 b20 (neg2 b9) (neg2 b5)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b51 : ¬ v 51 := u10x0 (d8802 v h) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b163 : ¬ v 163 := u5x2 h.g38.c4842 b27 b35 b51 (neg2 b235)
  have b168 : v 168 := u5x2 h.g38.c4833 b27 b35 b51 (neg2 b235)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b240 : v 240 := u9x0 (d8803 v h) b266 b45 b42 b37 b50 b29 b26 b20
  have b199 : v 199 := u5x3 h.g39.c5089 b20 b36 b44 (neg2 b240)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8805 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 235 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b50 : ¬ v 50 := u9x0 (d8800 v h) b35 b27 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u10x1 (d8796 v h) b50 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b33 : ¬ v 33 := u8x0 (d8788 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u15x0 (d8804 v h) b42 (neg2 b235) b36 b37 b50 b35 b81 b29 b26 b27 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b51 : v 51 := u5x3 h.g38.c4851 b27 b35 b43 (neg2 b235)
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  have b240 : v 240 := u5x4 h.g41.c5419 b29 b37 b45 b53
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b163 : v 163 := u5x2 h.g39.c5074 b20 b36 (neg2 b204) (neg2 b240)
  have b3 : v 3 := u5x0 h.g33.c4202 b33 b41 b49 b57
  have b122 : ¬ v 122 := u5x1 h.g36.c4581 b26 b42 b50 b58
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  exact u2x2 (d8055 v h) b261 b262

theorem d8806 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b50 : ¬ v 50 := u9x0 (d8800 v h) b35 b27 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u10x1 (d8796 v h) b50 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b42 : v 42 := u10x0 (d8805 v h) (neg2 b235) b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b51 : v 51 := u5x3 h.g38.c4851 b27 b35 b43 (neg2 b235)
  exact u10x10 (d8802 v h) (neg2 b51) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)

theorem d8807 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 235 ∨ v 36 ∨ v 37 ∨ v 35 ∨ v 27 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  exact u12x12 (d8798 v h) b37 (neg2 b199) b235 b53 b51 b35 b27 b21 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)

theorem d8808 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 89 ∨ v 52 ∨ v 51 ∨ v 45 ∨ v 235 ∨ v 36 ∨ v 37 ∨ v 50 ∨ v 35 ∨ v 29 ∨ v 26 ∨ v 27 ∨ v 20 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b240 : v 240 := u9x0 (d8803 v h) b266 b45 b42 b37 b50 b29 b26 b20
  have b163 : v 163 := u5x2 h.g39.c5077 b20 b36 b52 (neg2 b240)
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  exact u9x9 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35 b27

theorem d8809 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b50 : ¬ v 50 := u9x0 (d8800 v h) b35 b27 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u10x1 (d8796 v h) b50 b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b235 : ¬ v 235 := u9x0 (d8806 v h) b35 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u11x0 (d8807 v h) b235 b36 b37 b35 b27 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b42 : v 42 := u15x0 (d8808 v h) b89 b52 b51 b45 b235 b36 b37 b50 b35 b29 b26 b27 b20 b18
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d8810 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 50 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b204 : ¬ v 204 := u5x3 h.g39.c5092 b20 b36 b44 (neg2 b240)
  have b199 : v 199 := u5x3 h.g39.c5089 b20 b36 b44 (neg2 b240)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b168 : v 168 := u5x2 h.g41.c5397 b29 b37 b204 b61
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8811 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b42 : v 42 := u10x0 (d8810 v h) b44 b50 (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60) (neg2 b61)

theorem d8812 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 235 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b44 : v 44 := u10x0 (d8811 v h) b50 (neg2 b235) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  exact u5x5 h.g41.c5334 b21 b37 b45 b199 b61

theorem d8813 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 235 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u9x0 (d8812 v h) (neg2 b235) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  have b60 : v 60 := u5x4 h.g39.c5096 b20 b36 b44 b52
  have b45 : v 45 := u5x2 h.g41.c5419 b29 b37 b53 b240
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b199 : v 199 := u5x3 h.g35.c4521 b18 b34 b42 b58
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8814 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b50 : v 50 := u9x0 (d8812 v h) (neg2 b235) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b44 : v 44 := u9x0 (d8813 v h) (neg2 b235) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b127 : ¬ v 127 := u5x1 h.g38.c4824 b27 b43 b51 (neg2 b235)
  have b61 : v 61 := u5x4 h.g41.c5340 b21 b37 b45 b53
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  exact u4x4 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58) (neg2 b61)

theorem d8815 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 235 ∨ v 37 ∨ v 36 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d8816 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b35 : v 35 := u8x0 (d8809 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b235 : ¬ v 235 := u8x0 (d8814 v h) (neg2 b25) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u9x0 (d8815 v h) b235 b37 b36 b21 b20 (neg2 b9) (neg2 b7) (neg2 b2)
  have b50 : v 50 := u5x3 h.g35.c4525 b18 b34 b42 b235
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b44 : v 44 := u5x2 h.g39.c5094 b20 b36 b52 b235
  have b45 : v 45 := u5x2 h.g41.c5338 b21 b37 b53 b235
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d8817 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 41 ∨ v 45 ∨ v 36 ∨ v 44 ∨ v 37 ∨ v 25 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  have b60 : v 60 := u5x4 h.g39.c5096 b20 b36 b44 b52
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b61 : ¬ v 61 := u4x3 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g41.c5340 b21 b37 b45 b53 b61

theorem d8818 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 45 ∨ v 33 ∨ v 36 ∨ v 44 ∨ v 37 ∨ v 25 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b52 : v 52 := u12x0 (d8817 v h) b41 b45 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b57 : v 57 := u5x4 h.g34.c4364 b25 b33 b41 b49
  have b61 : v 61 := u5x4 h.g41.c5340 b21 b37 b45 b53
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d8819 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 43 ∨ v 45 ∨ v 35 ∨ v 36 ∨ v 44 ∨ v 37 ∨ ¬ v 235 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b204 : v 204 := u5x3 h.g38.c4845 b27 b35 b43 (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b60 : v 60 := u5x4 h.g39.c5093 b20 b36 b44 (neg2 b204)
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60) (neg2 b61)

theorem d8820 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 34 ∨ v 36 ∨ v 42 ∨ v 44 ∨ v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b41 : v 41 := u12x0 (d8818 v h) b45 b33 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u12x0 (d8819 v h) b43 b45 b35 b36 b44 b37 (neg2 b235) b21 b20 (neg2 b9) (neg2 b7)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b51 : ¬ v 51 := u10x0 (d8802 v h) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b6 : v 6 := u5x0 h.g37.c4770 b35 b43 b51 (neg2 b235)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b240 : v 240 := u9x0 (d8803 v h) b266 b45 b42 b37 b50 b29 b26 b20
  have b194 : v 194 := u5x3 h.g39.c5008 b8 b36 b44 (neg2 b240)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8821 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 36 ∨ v 42 ∨ v 44 ∨ v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b45 : v 45 := u14x0 (d8820 v h) (neg2 b34) b36 b42 b44 b37 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b240 : ¬ v 240 := u5x4 h.g39.c5089 b20 b36 b44 b199
  have b204 : v 204 := u5x3 h.g34.c4356 b25 b33 b41 b240
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8822 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 42 ∨ v 44 ∨ v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b34 : ¬ v 34 := u13x0 (d8821 v h) b36 b42 b44 b37 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b52 : v 52 := u5x3 h.g39.c5096 b20 b36 b44 b60
  have b204 : ¬ v 204 := u5x3 h.g39.c5093 b20 b36 b44 b60
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b41 : v 41 := u4x2 (d8040 v h) b204 b25 b57
  have b45 : v 45 := u5x2 h.g41.c5340 b21 b37 b53 b61
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d8823 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 61 ∨ v 60 ∨ v 57 ∨ v 33 ∨ v 44 ∨ v 37 ∨ ¬ v 235 ∨ v 25 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b208 : ¬ v 208 := u5x3 h.g41.c5337 b21 b37 b45 b61
  have b53 : v 53 := u5x3 h.g41.c5340 b21 b37 b45 b61
  have b199 : v 199 := u5x3 h.g41.c5334 b21 b37 b45 b61
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b41 : v 41 := u5x2 h.g34.c4364 b25 b33 b49 b57
  have b127 : v 127 := u5x1 h.g39.c5042 b20 b44 b52 b60
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8824 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 60 ∨ ¬ v 1 ∨ v 57 ∨ v 33 ∨ v 44 ∨ v 37 ∨ ¬ v 235 ∨ v 25 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b45 : v 45 := u15x0 (d8823 v h) b61 b60 b57 b33 b44 b37 (neg2 b235) b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8825 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b36 : v 36 := u12x0 (d8822 v h) b42 b44 b37 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  exact u14x14 (d8824 v h) b61 b60 (neg2 b1) b57 b33 b44 b37 (neg2 b235) b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b5)

theorem d8826 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b42 : v 42 := u11x0 (d8825 v h) b44 b37 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8827 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b44 : v 44 := u10x0 (d8826 v h) b37 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b61)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b27 : v 27 := u5x0 h.g38.c4824 (neg2 b127) b43 b51 (neg2 b235)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b168 : ¬ v 168 := u5x2 h.g39.c5087 b20 b36 b52 b60
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b194 : v 194 := u5x3 h.g33.c4196 b3 b33 b41 b57
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u3x3 h.g45.c6514 (neg2 b271) (neg2 b194) b26

theorem d8828 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 45 ∨ v 44 ∨ v 36 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b199 : v 199 := u5x3 h.g39.c5090 b20 b36 b44 b60
  have b52 : v 52 := u5x3 h.g39.c5096 b20 b36 b44 b60
  have b204 : ¬ v 204 := u5x3 h.g39.c5093 b20 b36 b44 b60
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b41 : v 41 := u4x2 (d8040 v h) b204 b25 b57
  have b127 : v 127 := u5x1 h.g40.c5286 b21 b45 b53 b61
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8829 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 44 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : v 37 := u9x0 (d8827 v h) b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b58 : ¬ v 58 := u11x0 (d8828 v h) b45 b44 b36 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4527 b18 b34 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g35.c4518 b18 b34 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b61 : ¬ v 61 := u4x3 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  exact u5x5 h.g40.c5280 b21 b127 b45 b199 b61

theorem d8830 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : v 37 := u9x0 (d8827 v h) b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b45 : v 45 := u10x0 (d8829 v h) b44 b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 h.g39.c5090 b20 b36 b44 b199 b60

theorem d8831 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b37 : v 37 := u9x0 (d8827 v h) b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b44 : v 44 := u9x0 (d8830 v h) b50 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b163 : v 163 := u5x2 h.g39.c5072 b20 b36 b199 b60
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b127 : v 127 := u5x1 h.g40.c5280 b21 b45 b199 b61
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d8832 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 37 ∨ v 44 ∨ v 53 ∨ v 52 ∨ v 49 ∨ v 25 ∨ v 21 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  have b60 : v 60 := u5x4 h.g39.c5096 b20 b36 b44 b52
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b61 : ¬ v 61 := u4x3 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5340 b21 b37 b45 b53 b61

theorem d8833 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 29 ∨ v 34 ∨ v 37 ∨ v 44 ∨ v 53 ∨ v 52 ∨ v 49 ∨ v 25 ∨ v 21 ∨ v 20 ∨ v 18 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : v 61 := u5x4 h.g41.c5340 b21 b37 b45 b53
  have b244 : ¬ v 244 := u5x4 h.g41.c5339 b21 b37 b45 b53
  have b240 : v 240 := u5x4 h.g41.c5419 b29 b37 b45 b53
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g47.c6702 b244
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b127 : v 127 := u5x1 h.g39.c5041 b20 b44 b52 (neg2 b240)
  have b41 : v 41 := u4x2 (d8046 v h) b25 b57 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b199 : v 199 := u5x3 h.g35.c4521 b18 b34 b42 b58
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8834 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u8x0 (d8831 v h) (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b36 : v 36 := u12x0 (d8832 v h) b37 b44 b53 b52 b49 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b27 : v 27 := u9x2 (d8800 v h) (neg2 b50) b35 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b45 : v 45 := u16x0 (d8833 v h) b29 b34 b37 b44 b53 b52 b49 b25 b21 b20 b18 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b57 : v 57 := u5x4 h.g34.c4364 b25 b33 b41 b49
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  exact u5x5 h.g35.c4521 b18 b34 b42 b199 b58

theorem d8835 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u8x0 (d8831 v h) (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b37 : v 37 := u9x0 (d8834 v h) b44 (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  have b60 : v 60 := u5x4 h.g39.c5096 b20 b36 b44 b52
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b61 : ¬ v 61 := u4x3 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b127 : v 127 := u5x1 h.g40.c5286 b21 b45 b53 b61
  have b199 : v 199 := u5x3 h.g35.c4521 b18 b34 b42 b58
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8836 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b50 : v 50 := u8x0 (d8831 v h) (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b44 : v 44 := u8x0 (d8835 v h) (neg2 b235) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b37 : v 37 := u5x1 h.g41.c5340 b21 b45 b53 b61
  exact u4x4 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34) (neg2 b37)

theorem d8837 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 44 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : ¬ v 235 := u7x0 (d8836 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b36 : v 36 := u5x1 h.g39.c5094 b20 b44 b52 b235
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : v 6 := u3x2 h.g45.c6432 (neg2 b261) (neg2 b127)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d8838 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 43 ∨ v 41 ∨ v 44 ∨ v 235 ∨ v 25 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b240 : v 240 := u4x3 (d8038 v h) b204 b25 b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8839 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 44 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : ¬ v 235 := u7x0 (d8836 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b36 : v 36 := u7x0 (d8838 v h) b43 b41 b44 b235 b25 b20
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b50 : v 50 := u5x3 h.g35.c4525 b18 b34 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8840 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : ¬ v 235 := u7x0 (d8836 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b53 : ¬ v 53 := u8x0 (d8837 v h) b44 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u8x0 (d8839 v h) b44 (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : v 37 := u5x1 h.g41.c5338 b21 b45 b53 b235
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  exact u7x7 (d8838 v h) b36 b43 b41 b44 b235 b25 b20

theorem d8841 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u7x0 (d8840 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b235 : ¬ v 235 := u7x0 (d8836 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b199 : v 199 := u5x3 h.g41.c5332 b21 b37 b45 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b163 : v 163 := u5x2 h.g39.c5078 b20 b36 b52 b60
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8842 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b25 : ¬ v 25 := u7x0 (d8816 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u7x0 (d8836 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u7x0 (d8840 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b37 : v 37 := u7x0 (d8841 v h) (neg2 b17) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b50 : v 50 := u5x3 h.g35.c4525 b18 b34 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8843 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 50 ∨ v 51 ∨ v 36 ∨ v 20 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b43 : v 43 := u5x2 h.g38.c4851 b27 b35 b51 (neg2 b235)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u15x15 (d8804 v h) b44 b42 (neg2 b235) b36 b37 b50 b35 b81 b29 b26 b27 b20 (neg2 b9) (neg2 b7) (neg2 b5)

theorem d8844 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 34 ∨ v 50 ∨ v 45 ∨ v 36 ∨ v 20 ∨ v 29 ∨ v 26 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b58 : v 58 := u5x4 h.g36.c4608 b26 b34 b42 b50
  have b204 : ¬ v 204 := u5x3 h.g39.c5092 b20 b36 b44 (neg2 b240)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  exact u5x5 h.g41.c5415 b29 b37 b45 b204 b61

theorem d8845 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 51 ∨ v 36 ∨ v 20 ∨ v 27 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b35 : v 35 := u5x1 h.g38.c4851 b27 b43 b51 (neg2 b235)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b57 : v 57 := u5x4 h.g34.c4277 b17 b33 b41 b199
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  exact u4x4 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57) (neg2 b60)

theorem d8846 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 45 ∨ v 36 ∨ v 20 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b51 : ¬ v 51 := u10x0 (d8802 v h) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b42 : ¬ v 42 := u12x0 (d8845 v h) b51 b36 b20 b27 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b34 : ¬ v 34 := u14x0 (d8843 v h) b50 b51 b36 b20 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u12x12 (d8844 v h) b42 b34 b50 b45 b36 b20 b29 b26 b37 b44 (neg2 b9) (neg2 b2)

theorem d8847 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 36 ∨ v 20 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b50 : v 50 := u13x0 (d8846 v h) b45 b36 b20 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  exact u5x5 h.g41.c5419 b29 b37 b45 b53 b240

theorem d8848 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 20 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b45 : v 45 := u12x0 (d8847 v h) b36 b20 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  exact u4x4 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57) (neg2 b60)

theorem d8849 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 45 ∨ v 35 ∨ ¬ v 25 ∨ v 37 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b53 : v 53 := u5x3 h.g41.c5421 b29 b37 b45 b61
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b163 : ¬ v 163 := u5x2 h.g38.c4842 b27 b35 b51 (neg2 b235)
  exact u4x4 (d8001 v h) b49 b57 b163 b17

theorem d8850 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 58 ∨ v 34 ∨ v 20 ∨ v 26 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : v 168 := u5x2 h.g36.c4590 b26 b34 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4599 b26 b34 b50 b58
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u2x2 (d7541 v h) (neg2 b267) b262

theorem d8851 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 35 ∨ v 27 ∨ ¬ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  exact u9x9 (d8797 v h) (neg2 b235) b379 b351 b323 b89 b52 b51 b35 b27

theorem d8852 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b36 : v 36 := u11x0 (d8848 v h) b20 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b50 : ¬ v 50 := u8x0 (d8851 v h) b35 b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u6x1 (d8850 v h) b50 b34 b20 b26 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b45 : v 45 := u11x1 (d8849 v h) (neg2 b58) b35 (neg2 b25) b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  exact u5x5 h.g38.c4848 b27 b35 b43 (neg2 b199) (neg2 b235)

theorem d8853 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 58 ∨ v 50 ∨ v 18 ∨ v 272 ∨ v 26 ∨ v 27 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u5x1 h.g36.c4581 b26 b42 b50 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u3x3 h.g45.c6515 (neg2 b271) (neg2 b199) b27

theorem d8854 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 50 ∨ v 45 ∨ v 18 ∨ v 21 ∨ ¬ v 25 ∨ v 37 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b58 : ¬ v 58 := u11x0 (d8849 v h) b45 b35 (neg2 b25) b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u8x0 (d8853 v h) b58 b50 b18 b272 b26 b27 b265
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b199 : ¬ v 199 := u5x3 h.g38.c4848 b27 b35 b43 (neg2 b235)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d8855 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 34 ∨ v 50 ∨ v 45 ∨ v 36 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b58 : v 58 := u5x4 h.g36.c4608 b26 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b53 : v 53 := u5x3 h.g41.c5421 b29 b37 b45 b61
  have b204 : v 204 := u5x3 h.g41.c5415 b29 b37 b45 b61
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b8 : v 8 := u5x0 h.g39.c5011 b36 b44 (neg2 b204) (neg2 b240)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  exact u2x2 (d8055 v h) b261 b262

theorem d8856 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 45 ∨ v 21 ∨ v 37 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d8857 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 45 ∨ v 36 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : v 20 := u10x0 (d8852 v h) (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b42 : ¬ v 42 := u10x0 (d8856 v h) b45 b21 b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b35 : v 35 := u13x0 (d8854 v h) b50 b45 b18 b21 (neg2 b25) b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u13x1 (d8855 v h) b42 b50 b45 b36 (neg2 b25) b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d8858 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 36 ∨ ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u12x0 (d8857 v h) b45 b36 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b240 : v 240 := u5x4 h.g41.c5419 b29 b37 b45 b53
  have b61 : v 61 := u5x4 h.g41.c5421 b29 b37 b45 b53
  have b8 : v 8 := u5x0 h.g39.c5014 b36 b44 b52 (neg2 b240)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  exact u2x2 (d8055 v h) b261 b262

theorem d8859 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 18 ∨ v 26 ∨ v 27 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b50 : v 50 := u8x2 (d8853 v h) b42 b58 b18 b272 b26 b27 b265
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  exact u8x8 (d8851 v h) (neg2 b50) b35 b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)

theorem d8860 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b20 : v 20 := u10x0 (d8852 v h) (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b45 : ¬ v 45 := u10x0 (d8859 v h) b18 b26 b27 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u11x1 (d8858 v h) b45 (neg2 b25) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b50 : ¬ v 50 := u8x0 (d8851 v h) b35 b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u13x13 (d8854 v h) b35 b50 b45 b18 b21 (neg2 b25) b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)

theorem d8861 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 18 ∨ v 42 ∨ ¬ v 34 ∨ v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : v 41 := u12x0 (d8818 v h) b45 b33 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u12x0 (d8819 v h) b43 b45 b35 b36 b44 b37 (neg2 b235) b21 b20 (neg2 b9) (neg2 b7)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b51 : ¬ v 51 := u10x0 (d8802 v h) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b6 : v 6 := u5x0 h.g37.c4770 b35 b43 b51 (neg2 b235)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b240 : v 240 := u9x0 (d8803 v h) b266 b45 b42 b37 b50 b29 b26 b20
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : v 194 := u5x3 h.g39.c5008 b8 b36 b44 (neg2 b240)
  exact u3x3 h.g45.c6481 (neg2 b267) (neg2 b194) b18

theorem d8862 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 41 ∨ v 20 ∨ v 36 ∨ v 25 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  exact u5x5 h.g39.c5093 b20 b36 b44 (neg2 b204) b60

theorem d8863 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 19 ∨ v 18 ∨ v 35 ∨ v 37 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d8864 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 42 ∨ ¬ v 34 ∨ v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b21 : v 21 := u16x0 (d8861 v h) b18 b42 (neg2 b34) b20 b36 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b158 : ¬ v 158 := u9x0 (d8863 v h) b368 b340 b312 b19 b18 b35 b37 b17
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b58 : v 58 := u5x4 h.g35.c4500 b18 (neg2 b122) b42 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4499 b18 (neg2 b122) b42 b50
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b204 : ¬ v 204 := u5x3 h.g39.c5010 b8 b36 b44 b230
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d8865 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 168 ∨ v 29 ∨ v 20 ∨ v 36 ∨ v 45 ∨ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  have b204 : v 204 := u4x1 (d8022 v h) b168 b25 b57
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b240 : ¬ v 240 := u5x4 h.g39.c5092 b20 b36 b44 (neg2 b204)
  exact u5x5 h.g41.c5419 b29 b37 b45 b53 b240

theorem d8866 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 33 ∨ v 35 ∨ v 20 ∨ v 36 ∨ v 45 ∨ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b41 : v 41 := u12x0 (d8818 v h) b45 b33 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u12x0 (d8819 v h) b43 b45 b35 b36 b44 b37 (neg2 b235) b21 b20 (neg2 b9) (neg2 b7)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b51 : ¬ v 51 := u10x0 (d8802 v h) b45 b44 b36 b37 b29 b20 (neg2 b9) (neg2 b7) (neg2 b5)
  have b6 : v 6 := u5x0 h.g37.c4770 b35 b43 b51 (neg2 b235)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b57 : v 57 := u11x0 (d8865 v h) b168 b29 b20 b36 b45 b25 b37 b44 (neg2 b9) (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b204 : ¬ v 204 := u5x3 h.g39.c5093 b20 b36 b44 b60
  exact u5x5 h.g41.c5415 b29 b37 b45 b204 b61

theorem d8867 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 20 ∨ v 36 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  exact u4x4 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57) (neg2 b60)

theorem d8868 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u10x0 (d8867 v h) b20 b36 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b18 : v 18 := u15x0 (d8864 v h) b42 (neg2 b34) b20 b36 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u14x0 (d8866 v h) b33 b35 b20 b36 b45 b25 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d8869 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 34 ∨ v 42 ∨ v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  exact u12x12 (d8844 v h) b42 b34 b50 b45 b36 b20 b29 b26 b37 b44 (neg2 b9) (neg2 b2)

theorem d8870 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 35 ∨ v 27 ∨ v 20 ∨ v 36 ∨ v 45 ∨ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b43 : v 43 := u12x1 (d8819 v h) b27 b45 b35 b36 b44 b37 (neg2 b235) b21 b20 (neg2 b9) (neg2 b7)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b52 : v 52 := u12x0 (d8817 v h) b41 b45 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b163 : ¬ v 163 := u5x2 h.g38.c4842 b27 b35 b51 (neg2 b235)
  have b61 : v 61 := u5x4 h.g41.c5322 b21 b37 b163 b53
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d8871 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u10x0 (d8867 v h) b20 b36 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u13x0 (d8868 v h) b20 b36 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u12x0 (d8869 v h) b34 b42 b20 b36 b50 b45 b37 b44 (neg2 b9) (neg2 b5) (neg2 b2)
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u15x0 (d8870 v h) b35 b27 b20 b36 b45 b25 b37 b44 (neg2 b235) b17 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b41 : v 41 := u9x1 (d8862 v h) (neg2 b58) b20 b36 b25 b44 (neg2 b7) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g39.c5090 b20 b36 b44 b60
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g38.c4848 b27 b35 b43 (neg2 b199) (neg2 b235)

theorem d8872 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 21 ∨ v 20 ∨ v 36 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  exact u4x4 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60) (neg2 b61)

theorem d8873 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 33 ∨ v 27 ∨ v 20 ∨ v 36 ∨ v 45 ∨ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b41 : v 41 := u12x0 (d8818 v h) b45 b33 b36 b44 b37 b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b199 : v 199 := u9x0 (d8872 v h) b21 b20 b36 b45 b37 b44 (neg2 b9) (neg2 b7)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b132 : v 132 := u5x1 h.g37.c4794 b27 b43 (neg2 b199) (neg2 b235)
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8874 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 36 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u10x0 (d8867 v h) b20 b36 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u13x0 (d8868 v h) b20 b36 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u12x0 (d8869 v h) b34 b42 b20 b36 b50 b45 b37 b44 (neg2 b9) (neg2 b5) (neg2 b2)
  have b35 : v 35 := u13x0 (d8871 v h) b20 b36 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b21 : v 21 := u14x0 (d8873 v h) b33 b27 b20 b36 b45 b25 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b41 : v 41 := u9x1 (d8862 v h) (neg2 b58) b20 b36 b25 b44 (neg2 b7) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g39.c5090 b20 b36 b44 b60
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b132 : v 132 := u5x1 h.g37.c4794 b27 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8875 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 42 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 18 ∨ v 21 ∨ v 19 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b158 : ¬ v 158 := u9x0 (d8863 v h) b368 b340 b312 b19 b18 b35 b37 b17
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b58 : v 58 := u5x4 h.g35.c4500 b18 (neg2 b122) b42 b50
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b199 : ¬ v 199 := u5x3 h.g37.c4750 b6 b35 b158 b59
  exact u5x5 h.g41.c5334 b21 b37 b45 b199 b61

theorem d8876 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 50 ∨ v 45 ∨ v 25 ∨ v 37 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b42 : ¬ v 42 := u10x0 (d8856 v h) b45 b21 b37 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u16x0 (d8875 v h) b42 b368 b340 b312 b18 b21 b19 b50 b45 b37 b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b53 : v 53 := u5x3 h.g41.c5340 b21 b37 b45 b61
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8877 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 21 ∨ v 34 ∨ v 20 ∨ v 50 ∨ v 45 ∨ v 25 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b61 : v 61 := u5x4 h.g41.c5334 b21 b37 b45 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b61)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b127 : v 127 := u5x1 h.g39.c5036 b20 b44 b199 b60
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b51 : v 51 := u5x3 h.g37.c4807 b27 (neg2 b127) b168 b59
  exact u4x4 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49) (neg2 b51)

theorem d8878 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 21 ∨ v 33 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  exact u14x14 (d8824 v h) b61 b60 (neg2 b1) b57 b33 b44 b37 (neg2 b235) b25 b21 b20 (neg2 b9) (neg2 b7) (neg2 b5)

theorem d8879 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u11x0 (d8876 v h) b50 b45 b25 b37 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u12x1 (d8874 v h) b20 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b199 : v 199 := u14x0 (d8877 v h) b21 b34 b20 b50 b45 b25 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b58 : ¬ v 58 := u12x0 (d8878 v h) b21 b33 b20 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b168 : v 168 := u5x2 h.g38.c4830 b27 b35 (neg2 b199) (neg2 b235)
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  exact u5x5 h.g14.c1680 b27 b73 b74 b75 b76

theorem d8880 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 18 ∨ v 35 ∨ v 33 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b21 : v 21 := u12x1 (d8878 v h) (neg2 b58) b33 b20 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b158 : ¬ v 158 := u9x0 (d8863 v h) b368 b340 b312 b19 b18 b35 b37 b17
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b51 : v 51 := u5x3 h.g37.c4761 b6 b35 (neg2 b163) (neg2 b235)
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  exact u4x4 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49) (neg2 b51)

theorem d8881 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b20 : ¬ v 20 := u11x0 (d8876 v h) b50 b45 b25 b37 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u12x1 (d8874 v h) b20 b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b18 : ¬ v 18 := u11x0 (d8879 v h) b50 b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u13x0 (d8880 v h) b18 b35 b33 b20 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b163 : v 163 := u5x2 h.g35.c4509 b18 b34 b50 b58
  have b42 : v 42 := u5x2 h.g35.c4527 b18 b34 b50 b58
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b51 : v 51 := u5x3 h.g38.c4842 b27 b35 (neg2 b163) (neg2 b235)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b199 : ¬ v 199 := u5x3 h.g38.c4839 b27 b35 (neg2 b163) (neg2 b235)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b61 : v 61 := u5x4 h.g41.c5421 b29 b37 b45 b53
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d8882 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 381 ∨ v 325 ∨ v 353 ∨ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8883 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u10x0 (d8881 v h) b45 b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b21 : v 21 := u5x0 h.g41.c5340 b37 b45 b53 b61
  have b29 : v 29 := u5x0 h.g41.c5421 b37 b45 b53 b61
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b132 : v 132 := u5x1 h.g37.c4779 b27 b168 b51 (neg2 b235)
  exact u5x5 h.g39.c5068 b20 (neg2 b132) b44 b52 (neg2 b240)

theorem d8884 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 60 ∨ v 58 ∨ v 199 ∨ v 42 ∨ v 269 ∨ v 37 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b36 : v 36 := u5x1 h.g39.c5090 b20 b44 b199 b60
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b18 : v 18 := u5x0 h.g35.c4521 b34 b42 b199 b58
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d8885 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b25 : ¬ v 25 := u9x0 (d8860 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b45 : v 45 := u9x0 (d8883 v h) b37 b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b20 : v 20 := u13x0 (d8884 v h) b60 b58 b199 b42 b269 b37 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b122 : ¬ v 122 := u5x1 h.g35.c4494 b18 b42 b199 b58
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  exact u2x2 (d8055 v h) b261 b262

theorem d8886 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 57 ∨ v 25 ∨ v 20 ∨ v 36 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b41 : v 41 := u9x1 (d8862 v h) (neg2 b58) b20 b36 b25 b44 (neg2 b7) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g39.c5090 b20 b36 b44 b60
  have b204 : ¬ v 204 := u5x3 h.g39.c5093 b20 b36 b44 b60
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : v 6 := u5x0 h.g37.c4767 b35 b43 (neg2 b199) (neg2 b235)
  have b168 : v 168 := u4x0 (d8022 v h) b204 b25 b57
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : ¬ v 262 := u3x0 h.g45.c6441 (neg2 b168) b8
  exact u2x2 (d8055 v h) b261 b262

theorem d8887 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 27 ∨ v 57 ∨ v 25 ∨ v 20 ∨ v 33 ∨ v 35 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : v 163 := u5x2 h.g34.c4259 b17 b33 b199 b57
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : v 51 := u5x3 h.g38.c4842 b27 b35 (neg2 b163) (neg2 b235)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  exact u4x4 (d8028 v h) b25 b168 b49 b57

theorem d8888 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 50 ∨ v 25 ∨ v 20 ∨ v 36 ∨ v 34 ∨ v 33 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b58 : ¬ v 58 := u12x0 (d8886 v h) b57 b25 b20 b36 b35 b44 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b199 : v 199 := u11x0 (d8887 v h) b27 b57 b25 b20 b33 b35 (neg2 b235) b17 (neg2 b5) (neg2 b1)
  have b163 : ¬ v 163 := u5x2 h.g38.c4839 b27 b35 (neg2 b199) (neg2 b235)
  have b168 : v 168 := u5x2 h.g38.c4830 b27 b35 (neg2 b199) (neg2 b235)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  exact u5x5 h.g20.c2655 b52 b77 b78 b79 b80

theorem d8889 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 25 ∨ v 20 ∨ v 36 ∨ v 34 ∨ v 33 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : v 57 := u15x0 (d8888 v h) b50 b25 b20 b36 b34 b33 b35 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b199 : v 199 := u5x3 h.g39.c5090 b20 b36 b44 b60
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b168 : v 168 := u5x2 h.g38.c4830 b27 b35 (neg2 b199) (neg2 b235)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d8890 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 20 ∨ ¬ v 1 ∨ v 36 ∨ v 34 ∨ v 33 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b50 : v 50 := u14x0 (d8889 v h) b25 b20 b36 b34 b33 b35 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b240 : ¬ v 240 := u5x4 h.g39.c5095 b20 b36 b44 b52
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  exact u4x4 (d8026 v h) b168 b240 b25 b49

theorem d8891 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 36 ∨ v 34 ∨ v 33 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b42 : ¬ v 42 := u10x0 (d8867 v h) b20 b36 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u13x0 (d8890 v h) b20 (neg2 b1) b36 b34 b33 b35 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b50 : ¬ v 50 := u8x0 (d8851 v h) b35 b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u6x1 (d8850 v h) b50 b34 b20 b26 b265
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b199 : v 199 := u5x3 h.g39.c5089 b20 b36 b44 (neg2 b240)
  have b52 : v 52 := u5x3 h.g39.c5095 b20 b36 b44 (neg2 b240)
  have b163 : ¬ v 163 := u5x2 h.g38.c4839 b27 b35 (neg2 b199) (neg2 b235)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  exact u4x4 (d8001 v h) b49 b57 b163 b17

theorem d8892 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 61 ∨ v 45 ∨ v 18 ∨ v 21 ∨ v 265 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u5x1 h.g40.c5280 b21 b45 b199 b61
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : v 6 := u3x2 h.g45.c6432 (neg2 b261) (neg2 b127)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d8893 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ ¬ v 240 ∨ v 29 ∨ v 61 ∨ v 57 ∨ v 45 ∨ v 25 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  have b204 : v 204 := u4x1 (d8022 v h) b168 b25 b57
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b132 : v 132 := u5x1 h.g41.c5367 b29 b45 b53 b61
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8894 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 81 ∨ v 375 ∨ v 347 ∨ v 319 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8895 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 168 ∨ v 61 ∨ v 57 ∨ v 45 ∨ v 50 ∨ v 25 ∨ v 34 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b240 : v 240 := u5x4 h.g36.c4588 b26 b34 b168 b50
  exact u10x10 (d8893 v h) b168 (neg2 b240) b29 b61 b57 b45 b25 b44 (neg2 b9) (neg2 b1)

theorem d8896 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 57 ∨ v 45 ∨ v 50 ∨ v 25 ∨ v 18 ∨ v 21 ∨ v 81 ∨ v 36 ∨ v 34 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 265 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b199 : v 199 := u8x0 (d8892 v h) b61 b45 b18 b21 b265 (neg2 b5) (neg2 b1)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b27 : ¬ v 27 := u13x0 (d8895 v h) b168 b61 b57 b45 b50 b25 b34 b44 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u5x5 h.g38.c4830 b27 b35 b168 (neg2 b199) (neg2 b235)

theorem d8897 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 45 ∨ v 50 ∨ v 25 ∨ v 18 ∨ v 21 ∨ v 81 ∨ v 36 ∨ v 34 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b61 : v 61 := u18x0 (d8896 v h) b57 b45 b50 b25 b18 b21 b81 b36 b34 b35 b44 (neg2 b235) b265 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b42 : v 42 := u5x2 h.g35.c4527 b18 b34 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8898 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 50 ∨ v 25 ∨ v 18 ∨ v 21 ∨ v 81 ∨ v 36 ∨ v 34 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : v 57 := u17x0 (d8897 v h) b45 b50 b25 b18 b21 b81 b36 b34 b35 b44 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b42 : v 42 := u5x2 h.g35.c4527 b18 b34 b50 b58
  have b199 : v 199 := u8x0 (d8892 v h) b61 b45 b18 b21 b265 (neg2 b5) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8899 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 25 ∨ ¬ v 1 ∨ v 18 ∨ v 21 ∨ v 81 ∨ v 36 ∨ v 34 ∨ v 35 ∨ v 44 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b45 : v 45 := u16x0 (d8898 v h) b50 b25 b18 b21 b81 b36 b34 b35 b44 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  exact u4x4 (d8013 v h) b41 b57 b17 b199

theorem d8900 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : v 37 := u8x0 (d8885 v h) b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b20 : v 20 := u12x0 (d8891 v h) b36 b34 b33 b35 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b50 : v 50 := u15x0 (d8899 v h) b25 (neg2 b1) b18 b21 b81 b36 b34 b35 b44 (neg2 b235) b17 (neg2 b9) (neg2 b5) (neg2 b2)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b27 : v 27 := u8x2 (d8851 v h) (neg2 b50) b35 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b204 : v 204 := u5x3 h.g36.c4584 b26 b34 b168 b58
  have b132 : v 132 := u5x1 h.g41.c5349 b29 b168 b53 b61
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8901 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 27 ∨ v 81 ∨ v 36 ∨ v 35 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b168 : v 168 := u5x2 h.g38.c4830 b27 b35 (neg2 b199) (neg2 b235)
  exact u9x9 (d8894 v h) (neg2 b168) b374 b346 b318 b81 b375 b347 b319 b36

theorem d8902 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b37 : v 37 := u8x0 (d8885 v h) b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b20 : v 20 := u12x0 (d8891 v h) b36 b34 b33 b35 b44 (neg2 b235) b17 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b25 : v 25 := u8x0 (d8900 v h) b44 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b50 : ¬ v 50 := u8x0 (d8851 v h) b35 b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u10x0 (d8859 v h) b18 b26 b27 (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u6x0 (d8901 v h) b27 b81 b36 b35 (neg2 b235)
  have b61 : v 61 := u8x1 (d8892 v h) b199 b45 b18 b21 b265 (neg2 b5) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b42 : v 42 := u5x2 h.g35.c4527 b18 b34 b50 b58
  exact u4x4 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41) (neg2 b42)

theorem d8903 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 58 ∨ ¬ v 266 ∨ v 199 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b122 : ¬ v 122 := u5x1 h.g35.c4494 b18 b42 b199 b58
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d8055 v h) b261 b262

theorem d8904 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 20 ∨ v 45 ∨ v 43 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d8905 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b44 : v 44 := u7x0 (d8902 v h) (neg2 b235) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u5x0 (d8903 v h) b58 (neg2 b266) b199 b42
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b37 : v 37 := u5x1 h.g41.c5334 b21 b45 b199 b61
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b204 : ¬ v 204 := u11x0 (d8904 v h) b310 b366 b338 b368 b340 b312 b20 b45 b43 b17
  have b26 : v 26 := u5x0 h.g36.c4584 b34 b168 b204 b58
  have b27 : v 27 := u5x0 h.g38.c4846 b35 b43 b204 b59
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8906 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 58 ∨ v 25 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b41 : v 41 := u9x1 (d8862 v h) (neg2 b58) b20 b36 b25 b44 (neg2 b7) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b29 : v 29 := u5x0 h.g41.c5415 b37 b45 b204 b61
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g38.c4852 b35 b43 b51 b59
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d8907 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ ¬ v 58 ∨ v 25 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b41 : v 41 := u9x1 (d8862 v h) (neg2 b58) b20 b36 b25 b44 (neg2 b7) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b21 : v 21 := u5x0 h.g41.c5338 b37 b45 b53 b235
  have b18 : v 18 := u5x0 h.g35.c4525 b34 b42 b50 b235
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d8908 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 61 ∨ v 59 ∨ v 45 ∨ v 37 ∨ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b199 : v 199 := u5x3 h.g41.c5334 b21 b37 b45 b61
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8909 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 18 ∨ v 35 ∨ v 34 ∨ v 59 ∨ v 235 ∨ v 17 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b6 : v 6 := u5x0 h.g37.c4750 b35 b158 (neg2 b199) b59
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d8910 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 25 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b34 : ¬ v 34 := u12x0 (d8906 v h) (neg2 b58) b25 b45 b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u13x0 (d8907 v h) b34 (neg2 b58) b25 b45 b20 b37 b44 b235 (neg2 b9) (neg2 b7) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b21 : v 21 := u13x0 (d8908 v h) b382 b354 b326 b93 b61 b59 b45 b37 b235 b17 (neg2 b9) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b50 : v 50 := u10x0 (d8909 v h) b18 b35 b34 b59 b235 b17 (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b29 : v 29 := u5x0 h.g41.c5421 b37 b45 b53 b61
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d8911 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b21 : v 21 := u5x0 h.g41.c5338 b37 b45 b53 b235
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b10 : v 10 := u5x0 h.g40.c5257 b37 b45 b53 b230
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d8912 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 58 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

end Cached8101.EightSquare
