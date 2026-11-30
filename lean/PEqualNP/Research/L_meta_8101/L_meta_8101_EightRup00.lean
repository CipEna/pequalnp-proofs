import PEqualNP.Research.L_meta_8101.L_meta_8101_EightInput

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d7529 (v : Nat → Prop) (h : Inputs v) : v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : ¬ v 97 := fun z => rejected z
  have b100 : ¬ v 100 := u1x0 h.g56.c7465 
  have b98 : ¬ v 98 := u1x0 h.g56.c7463 
  have b99 : ¬ v 99 := u1x0 h.g56.c7464 
  exact u4x4 h.g22.c3093 b97 b98 b99 b100

theorem d7530 (v : Nat → Prop) (h : Inputs v) : v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected z
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u2x2 h.g22.c3061 (neg2 b97) b65

theorem d7531 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected z)
  have b98 : ¬ v 98 := u1x0 h.g56.c7463 
  exact u2x2 h.g56.c7473 (neg2 b103) b98

theorem d7532 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected z)
  have b99 : ¬ v 99 := u1x0 h.g56.c7464 
  exact u2x2 h.g56.c7474 (neg2 b104) b99

theorem d7533 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr z)
  have b98 : ¬ v 98 := u1x0 h.g56.c7463 
  exact u3x3 h.g56.c7482 (neg2 b107) b98 b102

theorem d7534 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 := by
  apply Classical.byContradiction
  intro rejected
  have b108 : v 108 := Classical.byContradiction (fun z => rejected z)
  have b99 : ¬ v 99 := u1x0 h.g56.c7464 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  exact u3x3 h.g56.c7483 (neg2 b108) b99 b103

theorem d7535 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ v 102 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr z))
  have b98 : ¬ v 98 := u1x0 h.g56.c7463 
  exact u4x4 h.g56.c7491 (neg2 b111) b98 b102 b106

theorem d7536 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr z)
  have b99 : ¬ v 99 := u1x0 h.g56.c7464 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  exact u4x4 h.g56.c7492 (neg2 b112) b99 b103 b107

theorem d7537 (v : Nat → Prop) (h : Inputs v) : v 257 := by
  apply Classical.byContradiction
  intro rejected
  have b257 : ¬ v 257 := fun z => rejected z
  have b260 : ¬ v 260 := u1x0 h.g56.c7501 
  have b258 : ¬ v 258 := u1x0 h.g56.c7499 
  have b259 : ¬ v 259 := u1x0 h.g56.c7500 
  exact u4x4 h.g45.c6429 b257 b258 b259 b260

theorem d7538 (v : Nat → Prop) (h : Inputs v) : v 117 := by
  apply Classical.byContradiction
  intro rejected
  have b117 : ¬ v 117 := fun z => rejected z
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u2x2 h.g45.c6397 (neg2 b257) b117

theorem d7539 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 := by
  apply Classical.byContradiction
  intro rejected
  have b263 : v 263 := Classical.byContradiction (fun z => rejected z)
  have b258 : ¬ v 258 := u1x0 h.g56.c7499 
  exact u2x2 h.g56.c7509 (neg2 b263) b258

theorem d7540 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 := by
  apply Classical.byContradiction
  intro rejected
  have b264 : v 264 := Classical.byContradiction (fun z => rejected z)
  have b259 : ¬ v 259 := u1x0 h.g56.c7500 
  exact u2x2 h.g56.c7510 (neg2 b264) b259

theorem d7541 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr z)
  have b258 : ¬ v 258 := u1x0 h.g56.c7499 
  exact u3x3 h.g56.c7518 (neg2 b267) b258 b262

theorem d7542 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 := by
  apply Classical.byContradiction
  intro rejected
  have b268 : v 268 := Classical.byContradiction (fun z => rejected z)
  have b259 : ¬ v 259 := u1x0 h.g56.c7500 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  exact u3x3 h.g56.c7519 (neg2 b268) b259 b263

theorem d7543 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 262 ∨ v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr z))
  have b258 : ¬ v 258 := u1x0 h.g56.c7499 
  exact u4x4 h.g56.c7527 (neg2 b271) b258 b262 b266

theorem d7544 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b272 : v 272 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr z)
  have b259 : ¬ v 259 := u1x0 h.g56.c7500 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  exact u4x4 h.g56.c7528 (neg2 b272) b259 b263 b267

theorem d7551 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 64 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b57 : v 57 := u3x2 h.g55.c7433 (neg2 b382) (neg2 b117)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b3 : v 3 := u3x2 h.g45.c6431 (neg2 b261) (neg2 b117)
  have b16 : v 16 := u3x2 h.g45.c6437 (neg2 b261) (neg2 b148)
  exact u4x4 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57) (neg2 b64)

theorem d7557 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ v 18 ∨ v 2 ∨ v 69 ∨ ¬ v 24 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b11 : v 11 := u5x2 h.g9.c831 b2 (neg2 b65) b71 b72
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22) (neg2 b24)

theorem d7558 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ v 76 ∨ v 68 ∨ v 74 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b73 : ¬ v 73 := u3x1 h.g22.c3063 (neg2 b97) b17
  have b75 : v 75 := u4x2 h.g12.c1273 b73 b74 b76
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d7563 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 127 ∨ v 50 ∨ v 18 ∨ v 17 ∨ ¬ v 58 ∨ v 49 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b41 : v 41 := u5x2 h.g34.c4254 b17 (neg2 b117) b49 b235
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  exact u4x4 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b57) (neg2 b58)

theorem d7567 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 78 ∨ v 66 ∨ v 114 ∨ v 25 ∨ v 17 ∨ ¬ v 32 ∨ ¬ v 24 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b77 : ¬ v 77 := u3x1 h.g22.c3064 (neg2 b97) b25
  have b113 : ¬ v 113 := u3x0 h.g23.c3194 (neg2 b65) b1
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u5x4 h.g23.c3225 (neg2 b117) b113 b114 b115
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b29 : ¬ v 29 := u4x2 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b32)
  exact u5x5 h.g13.c1575 b25 b29 b66 (neg2 b79) b68

theorem d7587 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ v 26 ∨ ¬ v 32 ∨ v 69 ∨ v 2 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b11 : v 11 := u5x2 h.g9.c831 b2 (neg2 b65) b71 b72
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  exact u4x4 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b30) (neg2 b32)

theorem d7588 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 29 ∨ v 80 ∨ v 68 ∨ v 78 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b77 : ¬ v 77 := u3x1 h.g22.c3064 (neg2 b97) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  exact u5x5 h.g13.c1575 b25 b29 b66 (neg2 b79) b68

theorem d7601 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ v 17 ∨ v 127 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u5x3 h.g33.c4209 b17 b127 b163 b235
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57) (neg2 b58)

theorem d7605 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 235 ∨ v 127 ∨ v 17 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b41 : v 41 := u5x2 h.g34.c4248 b17 (neg2 b117) b199 b235
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  exact u4x4 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b57) (neg2 b58)

theorem d7648 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : v 273 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b3 : v 3 := u3x2 h.g45.c6431 (neg2 b261) (neg2 b117)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b1 : v 1 := u3x2 h.g46.c6530 (neg2 b273) (neg2 b117)
  have b9 : v 9 := u3x2 h.g45.c6401 (neg2 b257) (neg2 b136)
  have b10 : v 10 := u3x2 h.g45.c6434 (neg2 b261) (neg2 b136)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d7651 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 273 := by
  apply Classical.byContradiction
  intro rejected
  have b313 : v 313 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : v 273 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u3x2 h.g45.c6401 (neg2 b257) (neg2 b136)
  have b1 : v 1 := u3x2 h.g46.c6530 (neg2 b273) (neg2 b117)
  have b25 : v 25 := u3x2 h.g49.c6861 (neg2 b313) (neg2 b117)
  have b29 : v 29 := u3x2 h.g49.c6865 (neg2 b313) (neg2 b136)
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d7665 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 96 ∨ v 28 ∨ ¬ v 79 ∨ v 26 ∨ v 341 ∨ v 249 ∨ ¬ v 158 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b132 : ¬ v 132 := u3x1 h.g45.c6400 (neg2 b257) b7
  have b236 : ¬ v 236 := u3x0 h.g31.c3989 (neg2 b65) b7
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  exact u5x5 h.g52.c7124 (neg2 b79) b341 b342 b343 b344

theorem d7684 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 211 ∨ v 247 ∨ v 175 ∨ v 30 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b245 : ¬ v 245 := u3x0 h.g32.c4047 (neg2 b65) b11
  have b209 : ¬ v 209 := u3x0 h.g29.c3815 (neg2 b65) b11
  have b173 : ¬ v 173 := u3x0 h.g27.c3583 (neg2 b65) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d7686 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d7713 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 198 ∨ v 162 ∨ v 234 ∨ v 5 ∨ v 197 ∨ v 161 ∨ v 233 ∨ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b195 : ¬ v 195 := u3x0 h.g28.c3724 (neg2 b65) b5
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g44.c6235 b24 b127 b163 b199 b235

theorem d7732 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 35 ∨ ¬ v 116 ∨ v 223 ∨ v 221 ∨ v 222 ∨ ¬ v 17 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  exact u2x2 h.g30.c3913 (neg2 b224) b96

theorem d7741 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d7742 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 106 ∨ v 160 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 51 ∨ v 199 ∨ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b53 : ¬ v 53 := u7x0 (d7741 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b55 : v 55 := u5x3 h.g19.c2472 b49 b53 b66 b68
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d7743 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x1 h.g8.c716 (neg2 b43) (neg2 b51) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d7744 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u7x0 (d7741 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b54 : ¬ v 54 := u7x0 (d7743 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b55 : v 55 := u5x3 h.g19.c2490 b49 b53 b54 b68
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d7745 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 322 ∨ ¬ v 86 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b320 : ¬ v 320 := u3x0 h.g50.c6919 (neg2 b117) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  exact u4x4 h.g50.c6942 (neg2 b86) b320 b321 b322

theorem d7746 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 310 ∨ ¬ v 86 ∨ ¬ v 74 ∨ ¬ v 43 ∨ ¬ v 189 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b41 : v 41 := u4x0 (d7745 v h) b322 (neg2 b86) (neg2 b189)
  have b17 : ¬ v 17 := u4x0 h.g5.c422 (neg2 b19) (neg2 b41) (neg2 b43)
  have b309 : ¬ v 309 := u3x0 h.g49.c6828 (neg2 b117) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d7748 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 116 ∨ v 114 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b113 : ¬ v 113 := u3x0 h.g23.c3194 (neg2 b65) b1
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  exact u5x5 h.g23.c3225 (neg2 b117) b113 b114 b115 b116

theorem d7749 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 1 ∨ ¬ v 96 ∨ ¬ v 86 ∨ ¬ v 63 ∨ v 187 ∨ ¬ v 67 ∨ v 54 ∨ v 332 ∨ v 49 ∨ ¬ v 43 ∨ ¬ v 266 ∨ v 383 ∨ ¬ v 189 ∨ v 330 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b379 : ¬ v 379 := u3x0 h.g55.c7408 (neg2 b117) b49
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b186 : ¬ v 186 := u3x0 h.g28.c3671 (neg2 b86) b41
  have b322 : v 322 := u4x1 (d7745 v h) b41 (neg2 b86) (neg2 b189)
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b381 : ¬ v 381 := u3x0 h.g55.c7429 (neg2 b248) b54
  have b380 : v 380 := u4x2 h.g55.c7431 (neg2 b92) b379 b381
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b144 : ¬ v 144 := u3x1 h.g45.c6403 (neg2 b257) b13
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g51.c7016 (neg2 b331) b15
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d7750 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 53 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u8x0 (d7744 v h) b68 b49 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b67 : v 67 := u5x3 h.g19.c2484 b49 b53 b54 b68
  have b91 : ¬ v 91 := u5x3 h.g19.c2487 b49 b53 b54 b68
  have b55 : v 55 := u5x3 h.g19.c2490 b49 b53 b54 b68
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b106 : v 106 := u4x1 h.g22.c3159 b105 b107 b108
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b252 : ¬ v 252 := u5x4 h.g43.c5929 b23 b127 b47 b199
  have b63 : v 63 := u5x4 h.g43.c5930 b23 b127 b47 b199
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b160 : v 160 := u11x2 (d7742 v h) (neg2 b67) (neg2 b106) (neg2 b43) b49 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b84 : ¬ v 84 := u3x1 h.g31.c3984 (neg2 b234) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b17 : ¬ v 17 := u16x0 (d7749 v h) (neg2 b1) (neg2 b96) (neg2 b86) (neg2 b63) b187 (neg2 b67) b54 b332 b49 (neg2 b43) (neg2 b266) b383 (neg2 b189) b330 (neg2 b19)
  have b73 : ¬ v 73 := u3x1 h.g22.c3063 (neg2 b97) b17
  have b337 : ¬ v 337 := u3x0 h.g51.c7060 (neg2 b117) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b76 : ¬ v 76 := u3x1 h.g28.c3684 (neg2 b188) b17
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b11 : v 11 := u5x2 h.g9.c912 b5 (neg2 b65) b75 b76
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d7751 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 186 ∨ v 312 ∨ v 310 ∨ v 53 ∨ ¬ v 235 ∨ v 68 ∨ v 49 ∨ ¬ v 189 ∨ v 59 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3063 (neg2 b97) b17
  have b309 : ¬ v 309 := u3x0 h.g49.c6828 (neg2 b117) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b66 : v 66 := u5x2 h.g19.c2466 b49 b53 b67 b68
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b76 : ¬ v 76 := u3x1 h.g28.c3684 (neg2 b188) b17
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b13 : v 13 := u5x3 h.g9.c909 b5 (neg2 b65) (neg2 b66) b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b84 : ¬ v 84 := u3x1 h.g31.c3984 (neg2 b234) b35
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b33 : ¬ v 33 := u4x0 h.g8.c678 (neg2 b39) (neg2 b57) (neg2 b63)
  have b81 : v 81 := u4x0 h.g15.c1761 b82 b83 b84
  exact u3x3 h.g22.c3065 (neg2 b97) (neg2 b81) b33

theorem d7753 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 188 ∨ ¬ v 87 ∨ ¬ v 96 ∨ ¬ v 2 ∨ ¬ v 75 ∨ v 21 ∨ ¬ v 17 ∨ v 218 ∨ v 22 ∨ v 217 ∨ ¬ v 43 ∨ v 383 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b64 : ¬ v 64 := u4x3 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b56 : ¬ v 56 := u4x3 h.g5.c466 (neg2 b19) (neg2 b24) (neg2 b51)
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u3x2 h.g45.c6404 (neg2 b257) (neg2 b148)
  have b16 : v 16 := u5x0 h.g44.c6207 (neg2 b148) b48 b56 b64
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g2.c203 (neg2 b16) (neg2 b17) (neg2 b24)
  have b72 : v 72 := u5x4 h.g13.c1430 b18 b21 b22 (neg2 b75)
  exact u3x3 h.g28.c3683 (neg2 b188) (neg2 b72) b3

theorem d7754 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 160 ∨ ¬ v 17 ∨ v 218 ∨ v 186 ∨ v 22 ∨ v 46 ∨ v 53 ∨ ¬ v 235 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 189 ∨ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b66 : v 66 := u5x2 h.g19.c2466 b49 b53 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2159 b41 b46 b67 b68
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b24 : ¬ v 24 := u15x0 (d7753 v h) (neg2 b188) (neg2 b87) (neg2 b96) (neg2 b2) (neg2 b75) b21 (neg2 b17) b218 b22 b217 (neg2 b43) b383 (neg2 b51) (neg2 b19)
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b18 : v 18 := u5x0 h.g13.c1432 b21 b22 (neg2 b75) b24
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b112 : ¬ v 112 := u3x0 h.g23.c3191 (neg2 b96) b60
  have b109 : ¬ v 109 := u3x0 h.g22.c3161 (neg2 b65) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3169 (neg2 b66) b7
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d7755 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u8x0 (d7744 v h) b68 b49 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b323 : ¬ v 323 := u3x0 h.g50.c6944 (neg2 b117) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b54 : v 54 := u10x0 (d7750 v h) b53 b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b46 : ¬ v 46 := u4x1 h.g8.c716 (neg2 b43) (neg2 b51) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b17 : v 17 := u12x0 (d7751 v h) b186 b312 b310 b53 (neg2 b235) b68 b49 (neg2 b189) b59 b35 b5
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b67 : v 67 := u18x0 (d7754 v h) b160 (neg2 b17) b218 b186 b22 b46 b53 (neg2 b235) b68 b49 (neg2 b43) (neg2 b51) (neg2 b189) b59 (neg2 b163) b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : ¬ v 106 := u11x1 (d7742 v h) (neg2 b67) b160 (neg2 b43) b49 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  exact u4x4 h.g22.c3159 b105 b106 b107 b108

theorem d7756 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : v 61 := u5x4 h.g40.c5280 b21 b127 b45 b199
  have b46 : ¬ v 46 := u4x1 h.g8.c716 (neg2 b43) (neg2 b51) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c779 (neg2 b53) (neg2 b54) (neg2 b61)
  exact u5x5 h.g42.c5605 b22 b127 b46 b199 b62

theorem d7758 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 90 ∨ v 310 ∨ ¬ v 17 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b54 : ¬ v 54 := u7x0 (d7756 v h) (neg2 b53) (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b235 : v 235 := u8x0 (d7744 v h) b68 b49 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b379 : ¬ v 379 := u3x0 h.g55.c7408 (neg2 b117) b49
  have b351 : ¬ v 351 := u3x0 h.g53.c7176 (neg2 b117) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b160 : v 160 := u11x2 (d7742 v h) (neg2 b67) (neg2 b106) (neg2 b43) b49 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b84 : ¬ v 84 := u3x1 h.g31.c3984 (neg2 b234) b35
  have b248 : v 248 := u7x0 (d7746 v h) b310 (neg2 b86) (neg2 b74) (neg2 b43) (neg2 b189) (neg2 b19)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b353 : ¬ v 353 := u3x0 h.g53.c7197 (neg2 b248) b54
  have b381 : ¬ v 381 := u3x0 h.g55.c7429 (neg2 b248) b54
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b380 : v 380 := u4x2 h.g55.c7431 (neg2 b92) b379 b381
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  exact u3x3 h.g45.c6404 (neg2 b257) (neg2 b148) b15

theorem d7759 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 188 ∨ ¬ v 87 ∨ ¬ v 96 ∨ ¬ v 2 ∨ ¬ v 66 ∨ ¬ v 75 ∨ v 218 ∨ ¬ v 17 ∨ v 21 ∨ v 217 ∨ ¬ v 43 ∨ v 383 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b57 : v 57 := u3x2 h.g28.c3688 (neg2 b188) (neg2 b96)
  have b24 : ¬ v 24 := u15x0 (d7753 v h) (neg2 b188) (neg2 b87) (neg2 b96) (neg2 b2) (neg2 b75) b21 (neg2 b17) b218 b22 b217 (neg2 b43) b383 (neg2 b51) (neg2 b19)
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b18 : v 18 := u5x0 h.g13.c1432 b21 b22 (neg2 b75) b24
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b112 : ¬ v 112 := u3x0 h.g23.c3191 (neg2 b96) b60
  have b109 : ¬ v 109 := u3x0 h.g22.c3161 (neg2 b65) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3169 (neg2 b66) b7
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d7760 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 310 ∨ v 186 ∨ ¬ v 17 ∨ v 68 ∨ v 49 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u8x0 (d7744 v h) b68 b49 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b106 : ¬ v 106 := u12x0 (d7758 v h) b90 b310 (neg2 b17) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b22 : v 22 := u15x0 (d7759 v h) (neg2 b188) (neg2 b87) (neg2 b96) (neg2 b2) (neg2 b66) (neg2 b75) b218 (neg2 b17) b21 b217 (neg2 b43) b383 (neg2 b51) (neg2 b19)
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d7761 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : v 61 := u5x4 h.g40.c5280 b21 b127 b45 b199
  have b58 : ¬ v 58 := u4x2 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b61)
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  exact u5x5 h.g35.c4467 b18 b127 b42 b199 b58

theorem d7762 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 17 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b50 : ¬ v 50 := u7x0 (d7761 v h) (neg2 b53) (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b22 : ¬ v 22 := u4x1 h.g5.c436 (neg2 b19) (neg2 b43) (neg2 b46)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  exact u12x12 (d7760 v h) b90 b310 b186 (neg2 b17) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)

theorem d7763 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b351 : ¬ v 351 := u3x0 h.g53.c7176 (neg2 b117) b49
  have b379 : ¬ v 379 := u3x0 h.g55.c7408 (neg2 b117) b49
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b85 : ¬ v 85 := u3x1 h.g22.c3066 (neg2 b97) b41
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b54 : ¬ v 54 := u7x0 (d7756 v h) (neg2 b53) (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b107 : ¬ v 107 := u9x0 (d7762 v h) (neg2 b17) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b106 : v 106 := u4x1 h.g22.c3159 b105 b107 b108
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b87 : ¬ v 87 := u5x3 h.g17.c2144 b41 b45 b66 b68
  have b160 : v 160 := u11x2 (d7742 v h) (neg2 b67) (neg2 b106) (neg2 b43) b49 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b322 : v 322 := u4x1 (d7745 v h) b41 (neg2 b86) (neg2 b189)
  have b186 : ¬ v 186 := u3x0 h.g28.c3671 (neg2 b86) b41
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b353 : ¬ v 353 := u3x0 h.g53.c7197 (neg2 b248) b54
  have b381 : ¬ v 381 := u3x0 h.g55.c7429 (neg2 b248) b54
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b175 : ¬ v 175 := u3x0 h.g27.c3604 (neg2 b92) b54
  have b380 : v 380 := u4x2 h.g55.c7431 (neg2 b92) b379 b381
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b24 : v 24 := u3x2 h.g45.c6478 (neg2 b266) (neg2 b184)
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b90 : v 90 := u12x1 (d7758 v h) (neg2 b106) b310 (neg2 b17) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b56 : ¬ v 56 := u4x3 h.g5.c466 (neg2 b19) (neg2 b24) (neg2 b51)
  exact u3x3 h.g27.c3646 (neg2 b182) (neg2 b90) b56

theorem d7766 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 74 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u3x2 h.g22.c3108 (neg2 b102) (neg2 b90)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  exact u4x4 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d7770 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 58 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  exact u5x5 h.g35.c4467 b18 b127 b42 b199 b58

theorem d7771 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 96 ∨ v 58 ∨ ¬ v 49 ∨ ¬ v 51 ∨ v 59 ∨ ¬ v 163 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u3x2 h.g45.c6431 (neg2 b261) (neg2 b117)
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  exact u3x3 h.g56.c7450 (neg2 b384) (neg2 b194) b58

theorem d7772 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 49 ∨ v 233 ∨ ¬ v 102 ∨ ¬ v 235 ∨ v 41 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b261 : ¬ v 261 := u8x0 (d7771 v h) (neg2 b96) b58 (neg2 b49) (neg2 b51) b59 (neg2 b163) b35
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u5x0 h.g35.c4458 b127 (neg2 b158) b199 b58
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6795 (neg2 b117) b3
  have b230 : v 230 := u5x4 h.g33.c4170 b3 (neg2 b117) b41 (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d7773 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 49 ∨ v 67 ∨ ¬ v 75 ∨ ¬ v 70 ∨ v 41 ∨ v 17 ∨ v 68 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d7774 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 107 ∨ ¬ v 102 ∨ v 41 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b17 : ¬ v 17 := u8x0 (d7763 v h) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u5x4 h.g34.c4248 b17 (neg2 b117) b41 b199
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b58 : v 58 := u11x0 (d7772 v h) (neg2 b49) b233 (neg2 b102) (neg2 b235) b41 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u11x0 (d7773 v h) (neg2 b49) b67 (neg2 b75) (neg2 b70) b41 b17 b68 (neg2 b43) (neg2 b51) (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b261 : v 261 := u4x0 h.g45.c6462 b262 b263 b264
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b2 : v 2 := u3x2 h.g45.c6398 (neg2 b257) (neg2 b122)
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b1 : ¬ v 1 := u4x0 h.g2.c169 (neg2 b2) (neg2 b57) (neg2 b58)
  exact u3x3 h.g46.c6546 (neg2 b275) (neg2 b189) b1

theorem d7775 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 102 ∨ v 41 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u8x0 (d7763 v h) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b49 : ¬ v 49 := u11x0 (d7774 v h) (neg2 b107) (neg2 b102) b41 b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d7776 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 160 ∨ ¬ v 106 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : ¬ v 17 := u8x0 (d7763 v h) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u11x0 (d7742 v h) (neg2 b106) b160 (neg2 b43) b49 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  exact u5x5 h.g12.c1337 b17 b21 (neg2 b74) b67 b68

theorem d7777 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 41 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b107 : ¬ v 107 := u10x0 (d7775 v h) (neg2 b102) b41 b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b106 : v 106 := u4x1 h.g22.c3159 b105 b107 b108
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b49 : v 49 := u10x0 (d7776 v h) b160 (neg2 b106) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b261 : ¬ v 261 := u3x0 h.g45.c6431 (neg2 b117) b3
  have b305 : ¬ v 305 := u3x0 h.g48.c6795 (neg2 b117) b3
  have b230 : v 230 := u5x4 h.g33.c4170 b3 (neg2 b117) b41 (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u3x3 h.g48.c6804 (neg2 b306) (neg2 b158) b4

theorem d7778 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 66 ∨ ¬ v 74 ∨ v 41 ∨ v 17 ∨ v 68 ∨ ¬ v 43 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d7779 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 58 ∨ ¬ v 96 ∨ ¬ v 3 ∨ ¬ v 51 ∨ v 59 ∨ ¬ v 163 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b261 : ¬ v 261 := u8x0 (d7771 v h) (neg2 b96) b58 (neg2 b49) (neg2 b51) b59 (neg2 b163) b35
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  exact u4x4 h.g45.c6462 b261 b262 b263 b264

theorem d7780 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 68 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b17 : ¬ v 17 := u8x0 (d7763 v h) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b235 : v 235 := u5x4 h.g34.c4248 b17 (neg2 b117) b41 b199
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b102 : ¬ v 102 := u9x0 (d7777 v h) b41 b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b101 : v 101 := u4x0 h.g22.c3126 b102 b103 b104
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u3x2 h.g22.c3095 (neg2 b101) (neg2 b65)
  have b106 : v 106 := u4x1 h.g22.c3159 b105 b107 b108
  have b3 : v 3 := u3x2 h.g22.c3062 (neg2 b97) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b67 : v 67 := u8x0 (d7778 v h) b66 (neg2 b74) b41 b17 b68 (neg2 b43) (neg2 b19)
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b84 : ¬ v 84 := u3x1 h.g31.c3984 (neg2 b234) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b49 : ¬ v 49 := u8x0 (d7779 v h) b58 (neg2 b96) (neg2 b3) (neg2 b51) b59 (neg2 b163) b35
  have b53 : v 53 := u9x0 (d7755 v h) b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  exact u4x4 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43) (neg2 b47)

theorem d7781 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 57 ∨ ¬ v 61 ∨ v 276 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 189 ∨ v 59 ∨ v 274 ∨ ¬ v 163 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b261 : v 261 := u4x0 h.g45.c6462 b262 b263 b264
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d7783 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : v 61 := u5x4 h.g40.c5280 b21 b127 b45 b199
  have b63 : ¬ v 63 := u4x3 h.g9.c780 (neg2 b53) (neg2 b55) (neg2 b61)
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5930 b23 b127 b47 b199 b63

theorem d7784 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 383 ∨ v 355 ∨ ¬ v 189 ∨ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b93 : ¬ v 93 := u3x1 h.g22.c3068 (neg2 b97) b57
  have b326 : ¬ v 326 := u3x0 h.g50.c6969 (neg2 b117) b57
  have b354 : ¬ v 354 := u3x0 h.g53.c7201 (neg2 b117) b57
  have b382 : ¬ v 382 := u3x0 h.g55.c7433 (neg2 b117) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d7786 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 10 ∨ v 59 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b94 : v 94 := u2x1 h.g32.c4021 (neg2 b241)
  have b70 : ¬ v 70 := u3x1 h.g32.c4023 (neg2 b241) b10
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d7787 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 276 ∨ ¬ v 189 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b273 : ¬ v 273 := u3x0 h.g46.c6530 (neg2 b117) b1
  have b275 : ¬ v 275 := u3x0 h.g46.c6546 (neg2 b189) b1
  exact u5x5 h.g46.c6561 (neg2 b65) b273 b274 b275 b276

theorem d7792 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c718 (neg2 b43) (neg2 b51) (neg2 b56)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d7794 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d7795 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 51 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : ¬ v 53 := u7x0 (d7741 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b54 : ¬ v 54 := u7x0 (d7743 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b56 : ¬ v 56 := u7x0 (d7792 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b50 : ¬ v 50 := u7x0 (d7794 v h) b235 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b55 : v 55 := u5x3 h.g19.c2573 b50 b53 b54 b56
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d7796 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 375 ∨ v 347 ∨ v 319 ∨ ¬ v 189 ∨ v 373 ∨ v 345 ∨ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b81 : ¬ v 81 := u3x1 h.g22.c3065 (neg2 b97) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7797 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 53 ∨ v 54 ∨ v 205 ∨ v 50 ∨ v 9 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b136 : ¬ v 136 := u3x1 h.g45.c6401 (neg2 b257) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b91 : ¬ v 91 := u5x3 h.g19.c2570 b50 b53 b54 b56
  have b55 : v 55 := u5x3 h.g19.c2573 b50 b53 b54 b56
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b63 : v 63 := u5x4 h.g43.c5930 b23 b127 b47 b199
  have b68 : ¬ v 68 := u3x1 h.g29.c3806 (neg2 b207) b9
  have b49 : ¬ v 49 := u4x0 h.g9.c762 (neg2 b55) (neg2 b57) (neg2 b63)
  exact u9x9 (d7755 v h) b53 b68 b49 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)

theorem d7798 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 275 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c718 (neg2 b43) (neg2 b51) (neg2 b56)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b256 : ¬ v 256 := u5x4 h.g44.c6254 b24 b127 b48 b199
  have b64 : v 64 := u5x4 h.g44.c6255 b24 b127 b48 b199
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d7799 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 2 ∨ ¬ v 61 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b50 : ¬ v 50 := u7x0 (d7770 v h) b58 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u3x1 h.g45.c6401 (neg2 b257) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : v 81 := u4x0 h.g15.c1761 b82 b83 b84
  have b101 : ¬ v 101 := u3x0 h.g22.c3098 (neg2 b81) b34
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b290 : v 290 := u4x2 h.g47.c6685 (neg2 b81) b289 b291
  have b194 : ¬ v 194 := u3x1 h.g47.c6671 (neg2 b290) b34
  have b6 : v 6 := u5x0 h.g37.c4756 b35 (neg2 b163) b194 b59
  have b56 : ¬ v 56 := u9x0 (d7798 v h) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b53 : v 53 := u12x1 (d7797 v h) b56 b54 b205 b50 b9 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b55 : ¬ v 55 := u7x0 (d7783 v h) (neg2 b53) (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b225 : v 225 := u5x4 h.g40.c5173 b9 b37 b45 (neg2 b208)
  have b69 : v 69 := u5x1 h.g19.c2519 b50 b54 b55 b56
  have b3 : v 3 := u3x2 h.g22.c3062 (neg2 b97) (neg2 b69)
  have b41 : ¬ v 41 := u12x5 (d7781 v h) (neg2 b3) (neg2 b2) (neg2 b57) (neg2 b61) b276 (neg2 b43) (neg2 b189) b59 b274 (neg2 b163) b35
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  exact u5x5 h.g33.c4225 b17 b127 b41 (neg2 b189) (neg2 b225)

theorem d7800 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 275 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b46 : ¬ v 46 := u4x1 h.g8.c716 (neg2 b43) (neg2 b51) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d7801 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u3x1 h.g45.c6401 (neg2 b257) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b56 : ¬ v 56 := u9x0 (d7798 v h) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b54 : ¬ v 54 := u9x0 (d7800 v h) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b2 : ¬ v 2 := u9x1 (d7799 v h) b54 (neg2 b61) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g22.c3095 (neg2 b65) b2
  have b122 : ¬ v 122 := u3x1 h.g45.c6398 (neg2 b257) b2
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b53 : v 53 := u12x1 (d7797 v h) b56 b54 b205 b50 b9 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x0 h.g9.c760 (neg2 b53) (neg2 b57) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b351 : ¬ v 351 := u3x0 h.g53.c7176 (neg2 b117) b49
  have b379 : ¬ v 379 := u3x0 h.g55.c7408 (neg2 b117) b49
  have b225 : v 225 := u5x4 h.g40.c5173 b9 b37 b45 (neg2 b208)
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d7804 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 136 ∨ v 61 ∨ ¬ v 235 ∨ v 383 ∨ v 355 ∨ v 327 ∨ v 231 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d7805 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 81 ∨ v 160 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b83 : ¬ v 83 := u3x1 h.g31.c3976 (neg2 b233) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b106 : v 106 := u4x1 h.g22.c3159 b105 b107 b108
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7806 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 351 ∨ v 53 ∨ v 50 ∨ v 2 ∨ ¬ v 33 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b122 : ¬ v 122 := u3x1 h.g45.c6398 (neg2 b257) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b101 : ¬ v 101 := u3x0 h.g22.c3095 (neg2 b65) b2
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b41 : v 41 := u5x2 h.g34.c4249 b17 (neg2 b117) b199 (neg2 b225)
  have b49 : ¬ v 49 := u4x2 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b51)
  have b89 : ¬ v 89 := u3x1 h.g22.c3067 (neg2 b97) b49
  have b92 : ¬ v 92 := u5x4 h.g19.c2467 b49 b53 b66 b67
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  exact u4x4 h.g53.c7199 (neg2 b91) b351 b352 b353

theorem d7807 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 136 ∨ v 2 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b101 : ¬ v 101 := u3x0 h.g22.c3095 (neg2 b65) b2
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b122 : ¬ v 122 := u3x1 h.g45.c6398 (neg2 b257) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b61 : ¬ v 61 := u7x0 (d7801 v h) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b208 : ¬ v 208 := u8x0 (d7804 v h) (neg2 b136) b61 (neg2 b235) b383 b355 b327 b231
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b233 : ¬ v 233 := u7x0 (d7805 v h) b81 b160 b59 (neg2 b163) b35 b5
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b94 : ¬ v 94 := u12x0 (d7806 v h) b351 b53 b50 b2 (neg2 b33) (neg2 b43) (neg2 b57) (neg2 b51) b199 b59 b5
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b68 : ¬ v 68 := u3x1 h.g31.c3980 (neg2 b234) b5
  have b41 : v 41 := u8x0 (d7780 v h) b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b49 : v 49 := u9x2 (d7755 v h) b53 b68 (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  exact u4x4 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49) (neg2 b51)

theorem d7808 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 61 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  exact u5x5 h.g40.c5280 b21 b127 b45 b199 b61

theorem d7809 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b61 : ¬ v 61 := u7x0 (d7801 v h) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b53 : ¬ v 53 := u7x0 (d7808 v h) b61 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b208 : ¬ v 208 := u8x0 (d7804 v h) (neg2 b136) b61 (neg2 b235) b383 b355 b327 b231
  have b2 : v 2 := u9x2 (d7807 v h) b53 (neg2 b136) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b273 : v 273 := u5x1 h.g46.c6561 (neg2 b65) b274 b275 b276
  have b50 : ¬ v 50 := u7x0 (d7770 v h) b58 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u3x0 h.g45.c6497 (neg2 b117) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d7810 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 275 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b252 : ¬ v 252 := u5x4 h.g43.c5929 b23 b127 b47 b199
  have b63 : v 63 := u5x4 h.g43.c5930 b23 b127 b47 b199
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b144 : ¬ v 144 := u3x1 h.g45.c6403 (neg2 b257) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d7811 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 55 ∨ v 56 ∨ v 53 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u5x0 h.g19.c2492 b53 b54 b55 b56
  have b50 : v 50 := u5x0 h.g19.c2573 b53 b54 b55 b56
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  exact u7x7 (d7770 v h) (neg2 b50) b58 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)

theorem d7812 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b235 : v 235 := u6x0 (d7795 v h) (neg2 b43) (neg2 b19) (neg2 b51) b199 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b61 : ¬ v 61 := u7x0 (d7801 v h) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b53 : ¬ v 53 := u7x0 (d7808 v h) b61 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)
  have b136 : ¬ v 136 := u7x0 (d7809 v h) (neg2 b43) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u5x3 h.g46.c6561 (neg2 b65) b273 b274 b276
  have b56 : ¬ v 56 := u9x0 (d7798 v h) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b55 : ¬ v 55 := u9x0 (d7810 v h) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b54 : v 54 := u10x0 (d7811 v h) b55 b56 b53 (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  exact u9x9 (d7800 v h) (neg2 b54) (neg2 b275) (neg2 b1) (neg2 b43) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)

theorem d7813 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u4x0 h.g45.c6462 b262 b263 b264
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u3x2 h.g45.c6398 (neg2 b257) (neg2 b122)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b11 : ¬ v 11 := u4x1 h.g1.c151 (neg2 b2) (neg2 b50) (neg2 b54)
  have b42 : v 42 := u5x2 h.g35.c4467 b18 b127 b199 b58
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b46 : ¬ v 46 := u4x1 h.g8.c711 (neg2 b42) (neg2 b50) (neg2 b54)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u5x5 h.g42.c5604 b22 b127 b46 b199 (neg2 b248)

theorem d7814 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 58 ∨ ¬ v 235 ∨ v 356 ∨ v 328 ∨ v 384 ∨ v 383 ∨ v 355 ∨ v 327 ∨ v 231 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d7815 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 158 ∨ v 58 ∨ ¬ v 33 ∨ v 50 ∨ ¬ v 1 ∨ v 272 ∨ ¬ v 189 ∨ ¬ v 163 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u3x0 h.g45.c6497 (neg2 b117) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d7816 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 33 ∨ ¬ v 235 ∨ v 356 ∨ v 328 ∨ v 384 ∨ v 55 ∨ v 56 ∨ v 50 ∨ ¬ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 383 ∨ ¬ v 51 ∨ v 355 ∨ v 199 ∨ ¬ v 189 ∨ v 327 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b70 : v 70 := u5x2 h.g19.c2555 b50 b53 b55 b56
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b231 : ¬ v 231 := u3x0 h.g31.c3956 (neg2 b65) b5
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b2 : ¬ v 2 := u11x0 (d7815 v h) (neg2 b18) (neg2 b158) b58 (neg2 b33) b50 (neg2 b1) b272 (neg2 b189) (neg2 b163) (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g22.c3095 (neg2 b65) b2
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b49 : v 49 := u5x0 h.g19.c2474 b53 b66 b55 b56
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b305 : ¬ v 305 := u3x0 h.g48.c6795 (neg2 b117) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b41 : ¬ v 41 := u4x0 h.g8.c705 (neg2 b46) (neg2 b49) (neg2 b54)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b230 : v 230 := u5x4 h.g33.c4170 b3 (neg2 b117) b41 (neg2 b189)
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d7817 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 356 ∨ v 328 ∨ v 384 ∨ v 55 ∨ v 56 ∨ v 50 ∨ ¬ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b58 : v 58 := u21x0 (d7816 v h) (neg2 b33) (neg2 b235) b356 b328 b384 b55 b56 b50 (neg2 b54) (neg2 b1) b53 b383 (neg2 b51) b355 b199 (neg2 b189) b327 (neg2 b163) b5 (neg2 b19)
  have b2 : ¬ v 2 := u4x1 h.g2.c169 (neg2 b1) (neg2 b57) (neg2 b58)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b101 : ¬ v 101 := u3x0 h.g22.c3095 (neg2 b65) b2
  have b122 : ¬ v 122 := u3x1 h.g45.c6398 (neg2 b257) b2
  have b102 : v 102 := u4x1 h.g22.c3126 b101 b103 b104
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b262 : v 262 := u4x1 h.g45.c6462 b261 b263 b264
  have b49 : v 49 := u5x0 h.g19.c2474 b53 b66 b55 b56
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b41 : v 41 := u5x2 h.g34.c4249 b17 (neg2 b117) b199 (neg2 b225)
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d7818 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 46 ∨ v 235 ∨ ¬ v 54 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : ¬ v 41 := u4x0 h.g8.c705 (neg2 b46) (neg2 b49) (neg2 b54)
  exact u5x5 h.g34.c4248 b17 (neg2 b117) b41 b199 b235

theorem d7819 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 235 ∨ ¬ v 1 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b261 : ¬ v 261 := u3x0 h.g45.c6431 (neg2 b117) b3
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  exact u4x4 h.g45.c6462 b261 b262 b263 b264

theorem d7820 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 247 ∨ ¬ v 2 ∨ v 246 ∨ ¬ v 46 ∨ v 235 ∨ v 176 ∨ ¬ v 1 ∨ ¬ v 57 ∨ v 199 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b300 : v 300 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b194 : ¬ v 194 := u3x1 h.g48.c6754 (neg2 b300) b58
  have b6 : v 6 := u5x0 h.g37.c4756 b35 (neg2 b163) b194 b59
  have b17 : ¬ v 17 := u8x0 (d7819 v h) (neg2 b6) (neg2 b2) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b41 : v 41 := u5x2 h.g34.c4248 b17 (neg2 b117) b199 b235
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b11 : ¬ v 11 := u4x1 h.g1.c117 (neg2 b1) (neg2 b41) (neg2 b46)
  have b212 : ¬ v 212 := u3x1 h.g48.c6757 (neg2 b300) b62
  have b245 : ¬ v 245 := u3x0 h.g32.c4047 (neg2 b65) b11
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d7821 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 55 ∨ v 56 ∨ ¬ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b159 : ¬ v 159 := u3x0 h.g26.c3492 (neg2 b65) b5
  have b105 : ¬ v 105 := u3x0 h.g22.c3128 (neg2 b65) b5
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b49 : ¬ v 49 := u7x0 (d7818 v h) (neg2 b46) b235 (neg2 b54) (neg2 b51) b199 (neg2 b19)
  have b66 : v 66 := u5x2 h.g19.c2474 b49 b53 b55 b56
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u4x2 h.g22.c3159 b105 b106 b108
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b300 : ¬ v 300 := u15x0 (d7820 v h) b247 (neg2 b2) b246 (neg2 b46) b235 b176 (neg2 b1) (neg2 b57) b199 b59 (neg2 b163) b35 b127 (neg2 b19)
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u3x2 h.g45.c6401 (neg2 b257) (neg2 b136)
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  have b82 : v 82 := u2x1 h.g24.c3325 (neg2 b133)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  exact u5x5 h.g15.c1825 b33 b37 (neg2 b82) b67 b68

theorem d7822 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 33 ∨ v 375 ∨ v 347 ∨ v 319 ∨ v 291 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 373 ∨ v 345 ∨ v 289 ∨ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b61 : v 61 := u3x2 h.g50.c6989 (neg2 b328) (neg2 b208)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b290 : ¬ v 290 := u3x0 h.g47.c6674 (neg2 b212) b38
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7823 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 33 ∨ v 375 ∨ v 347 ∨ v 319 ∨ v 291 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 373 ∨ v 345 ∨ v 289 ∨ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b356 : v 356 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b61 : v 61 := u3x2 h.g53.c7221 (neg2 b356) (neg2 b208)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b290 : ¬ v 290 := u3x0 h.g47.c6675 (neg2 b216) b39
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7824 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 56 ∨ ¬ v 54 ∨ ¬ v 275 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b50 : ¬ v 50 := u9x0 (d7813 v h) (neg2 b54) (neg2 b1) (neg2 b275) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b235 : v 235 := u11x0 (d7821 v h) b55 b56 (neg2 b54) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b328 : ¬ v 328 := u13x0 (d7822 v h) (neg2 b33) b375 b347 b319 b291 (neg2 b1) (neg2 b275) (neg2 b57) b373 b345 b289 b317
  have b356 : ¬ v 356 := u13x0 (d7823 v h) (neg2 b33) b375 b347 b319 b291 (neg2 b1) (neg2 b275) (neg2 b57) b373 b345 b289 b317
  have b384 : v 384 := u15x3 (d7817 v h) (neg2 b235) b356 b328 b55 b56 b50 (neg2 b54) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b61 : v 61 := u3x2 h.g56.c7453 (neg2 b384) (neg2 b208)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b290 : ¬ v 290 := u3x0 h.g47.c6676 (neg2 b220) b40
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7825 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 33 ∨ v 375 ∨ v 347 ∨ v 319 ∨ v 291 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 373 ∨ v 345 ∨ v 289 ∨ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b384 : v 384 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b61 : v 61 := u3x2 h.g56.c7453 (neg2 b384) (neg2 b208)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b290 : ¬ v 290 := u3x0 h.g47.c6676 (neg2 b220) b40
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d7828 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 23 ∨ ¬ v 55 ∨ v 22 ∨ ¬ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b11 : ¬ v 11 := u4x0 h.g2.c166 (neg2 b13) (neg2 b54) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b46 : ¬ v 46 := u4x0 h.g8.c726 (neg2 b47) (neg2 b54) (neg2 b55)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u5x5 h.g42.c5604 b22 b127 b46 b199 (neg2 b248)

theorem d7829 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 22 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d7830 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b47 : ¬ v 47 := u4x1 h.g8.c726 (neg2 b46) (neg2 b54) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b13 : ¬ v 13 := u10x0 (d7828 v h) b23 (neg2 b55) b22 (neg2 b54) (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b252 : ¬ v 252 := u5x4 h.g43.c5929 b23 b127 b47 b199
  have b144 : ¬ v 144 := u3x1 h.g45.c6403 (neg2 b257) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d7831 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 275 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b55 : ¬ v 55 := u9x0 (d7830 v h) (neg2 b54) (neg2 b1) (neg2 b275) (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b56 : v 56 := u10x1 (d7824 v h) b55 (neg2 b54) (neg2 b275) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c727 (neg2 b46) (neg2 b54) (neg2 b56)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b256 : ¬ v 256 := u5x4 h.g44.c6254 b24 b127 b48 b199
  have b64 : v 64 := u5x4 h.g44.c6255 b24 b127 b48 b199
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d7832 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 256 ∨ v 15 ∨ v 24 ∨ ¬ v 275 ∨ v 355 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b253 : ¬ v 253 := u3x0 h.g33.c4097 (neg2 b65) b15
  have b144 : ¬ v 144 := u3x1 h.g45.c6403 (neg2 b257) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b74 : v 74 := u5x2 h.g9.c902 b5 (neg2 b65) b13 b15
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  exact u2x2 h.g33.c4112 (neg2 b255) b95

theorem d7833 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 13 ∨ ¬ v 48 ∨ v 359 ∨ v 357 ∨ ¬ v 56 ∨ v 22 ∨ v 55 ∨ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ v 53 ∨ ¬ v 57 ∨ v 199 ∨ v 358 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b41 : ¬ v 41 := u4x0 h.g8.c735 (neg2 b48) (neg2 b57) (neg2 b64)
  have b49 : ¬ v 49 := u4x0 h.g9.c763 (neg2 b56) (neg2 b57) (neg2 b64)
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b235 : ¬ v 235 := u3x1 h.g53.c7252 (neg2 b360) b5
  have b17 : v 17 := u5x0 h.g34.c4248 (neg2 b117) b41 b199 b235
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b11 : ¬ v 11 := u4x0 h.g1.c138 (neg2 b13) (neg2 b46) (neg2 b47)
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : ¬ v 248 := u3x1 h.g53.c7255 (neg2 b360) b11
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d7834 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 247 ∨ v 15 ∨ v 176 ∨ v 22 ∨ ¬ v 275 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b245 : ¬ v 245 := u3x0 h.g32.c4047 (neg2 b65) b11
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b75 : v 75 := u5x3 h.g9.c914 b5 (neg2 b65) b11 b15
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d7835 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 24 ∨ ¬ v 56 ∨ v 22 ∨ v 55 ∨ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ v 53 ∨ ¬ v 57 ∨ v 383 ∨ v 355 ∨ v 199 ∨ v 59 ∨ v 358 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b48 : v 48 := u5x2 h.g44.c6254 b24 b127 b199 (neg2 b256)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b13 : v 13 := u7x0 (d7832 v h) (neg2 b256) b15 b24 (neg2 b275) b355 b5
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b64 : ¬ v 64 := u16x0 (d7833 v h) (neg2 b13) (neg2 b48) b359 b357 (neg2 b56) b22 b55 b54 (neg2 b1) (neg2 b275) b53 (neg2 b57) b199 b358 b5
  have b11 : v 11 := u7x0 (d7834 v h) b247 b15 b176 b22 (neg2 b275) b5
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b73 : v 73 := u5x1 h.g21.c2925 b59 b62 b63 b64
  have b23 : v 23 := u5x0 h.g43.c5936 b127 b47 b55 b63
  have b17 : v 17 := u3x2 h.g22.c3063 (neg2 b97) (neg2 b73)
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17) (neg2 b23)

theorem d7836 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 22 ∨ v 55 ∨ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ v 53 ∨ ¬ v 57 ∨ v 383 ∨ ¬ v 51 ∨ v 355 ∨ v 199 ∨ v 59 ∨ v 358 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b15 : v 15 := u16x0 (d7835 v h) b24 (neg2 b56) b22 b55 b54 (neg2 b1) (neg2 b275) b53 (neg2 b57) b383 b355 b199 b59 b358 b5
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b49 : ¬ v 49 := u4x2 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b56)
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b11 : ¬ v 11 := u4x0 h.g1.c139 (neg2 b15) (neg2 b46) (neg2 b48)
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b245 : ¬ v 245 := u3x0 h.g32.c4047 (neg2 b65) b11
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b75 : v 75 := u5x3 h.g9.c913 b5 (neg2 b65) b11 (neg2 b68)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d7837 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 55 ∨ v 54 ∨ v 53 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u5x0 h.g19.c2492 b53 b54 b55 b56
  have b50 : v 50 := u5x0 h.g19.c2573 b53 b54 b55 b56
  have b52 : v 52 := u5x0 h.g20.c2735 b53 b54 b55 b56
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b60 : ¬ v 60 := u4x3 h.g9.c759 (neg2 b49) (neg2 b52) (neg2 b57)
  have b20 : ¬ v 20 := u4x1 h.g5.c462 (neg2 b19) (neg2 b51) (neg2 b52)
  have b42 : v 42 := u5x2 h.g35.c4467 b18 b127 b199 b58
  have b44 : v 44 := u5x2 h.g39.c5036 b20 b127 b199 b60
  exact u4x4 h.g8.c709 (neg2 b42) (neg2 b44) (neg2 b50) (neg2 b52)

theorem d7838 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 56 ∨ ¬ v 275 ∨ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b64 : ¬ v 64 := u4x3 h.g9.c763 (neg2 b49) (neg2 b56) (neg2 b57)
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b41 : ¬ v 41 := u4x0 h.g8.c707 (neg2 b48) (neg2 b49) (neg2 b56)
  have b85 : ¬ v 85 := u3x1 h.g22.c3066 (neg2 b97) b41
  have b348 : ¬ v 348 := u3x0 h.g52.c7151 (neg2 b117) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b235 : v 235 := u5x4 h.g34.c4248 b17 (neg2 b117) b41 b199
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d7840 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 256 ∨ v 15 ∨ v 24 ∨ ¬ v 275 ∨ v 327 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b253 : ¬ v 253 := u3x0 h.g33.c4097 (neg2 b65) b15
  have b140 : ¬ v 140 := u3x1 h.g45.c6402 (neg2 b257) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b75 : v 75 := u5x3 h.g9.c914 b5 (neg2 b65) b11 b15
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b254 : v 254 := u4x2 h.g33.c4120 (neg2 b256) b253 b255
  exact u2x2 h.g33.c4104 (neg2 b254) b94

theorem d7841 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 68 ∨ ¬ v 22 ∨ v 24 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 355 ∨ v 199 ∨ v 327 ∨ v 358 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u4x1 h.g45.c6495 b265 b267 b268
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b148 : ¬ v 148 := u3x1 h.g45.c6404 (neg2 b257) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b13 : v 13 := u7x0 (d7832 v h) (neg2 b256) b15 b24 (neg2 b275) b355 b5
  have b235 : ¬ v 235 := u3x1 h.g53.c7252 (neg2 b360) b5
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b11 : v 11 := u7x0 (d7840 v h) (neg2 b256) b15 b24 (neg2 b275) b327 b5
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b41 : v 41 := u5x2 h.g34.c4248 b17 (neg2 b117) b199 b235
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d7842 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 48 ∨ ¬ v 15 ∨ ¬ v 68 ∨ ¬ v 22 ∨ v 55 ∨ ¬ v 1 ∨ ¬ v 57 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b65 : v 65 := u1x0 (d7530 v h) 
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b13 : v 13 := u5x3 h.g9.c919 b5 (neg2 b65) b11 (neg2 b68)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b47 : ¬ v 47 := u4x2 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b48)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  exact u5x5 h.g43.c5936 b23 b127 b47 b55 b63

theorem d7843 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 54 ∨ ¬ v 275 ∨ v 53 ∨ v 43 ∨ v 383 ∨ ¬ v 51 ∨ v 355 ∨ v 199 ∨ ¬ v 189 ∨ v 327 ∨ v 59 ∨ v 358 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b257 : v 257 := u1x0 (d7537 v h) 
  have b97 : v 97 := u1x0 (d7529 v h) 
  have b117 : v 117 := u1x0 (d7538 v h) 
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b127 : ¬ v 127 := u3x1 h.g45.c6399 (neg2 b257) b5
  have b56 : v 56 := u9x0 (d7837 v h) b55 b54 b53 (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b22 : v 22 := u16x1 (d7836 v h) (neg2 b56) b55 b54 (neg2 b1) (neg2 b275) b53 (neg2 b57) b383 (neg2 b51) b355 b199 b59 b358 b5 (neg2 b19)
  have b49 : ¬ v 49 := u10x0 (d7838 v h) (neg2 b56) (neg2 b275) b43 (neg2 b57) (neg2 b51) b199 (neg2 b189) b127 (neg2 b19)
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b15 : v 15 := u12x0 (d7841 v h) (neg2 b68) (neg2 b22) b24 (neg2 b1) (neg2 b275) (neg2 b57) b355 b199 b327 b358 b5
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b41 : ¬ v 41 := u4x2 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 h.g22.c3066 (neg2 b97) b41
  have b348 : ¬ v 348 := u3x0 h.g52.c7151 (neg2 b117) b41
  have b376 : ¬ v 376 := u3x0 h.g55.c7383 (neg2 b117) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b17 : ¬ v 17 := u9x0 (d7842 v h) (neg2 b48) (neg2 b15) (neg2 b68) (neg2 b22) b55 (neg2 b1) (neg2 b57) b5
  have b235 : v 235 := u5x4 h.g34.c4248 b17 (neg2 b117) b41 b199
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d7844 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 71 ∨ v 2 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c813 b2 (neg2 b65) b70 b71 b72

theorem d7846 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 71 ∨ v 2 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c815 b2 (neg2 b65) b70 b71 b15

theorem d7847 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 67 ∨ v 2 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c816 b2 (neg2 b65) b70 (neg2 b67) b72

theorem d7851 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 13 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c820 b2 (neg2 b65) b70 b13 (neg2 b68)

theorem d7862 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 2 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c831 b2 (neg2 b65) b11 b71 b72

theorem d7863 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 2 ∨ v 11 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c832 b2 (neg2 b65) b11 b71 (neg2 b68)

theorem d7864 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 2 ∨ v 15 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c833 b2 (neg2 b65) b11 b71 b15

theorem d7865 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 67 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c834 b2 (neg2 b65) b11 (neg2 b67) b72

theorem d7866 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 11 ∨ ¬ v 68 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c835 b2 (neg2 b65) b11 (neg2 b67) (neg2 b68)

theorem d7867 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 2 ∨ v 11 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c836 b2 (neg2 b65) b11 (neg2 b67) b15

theorem d7868 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 13 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c837 b2 (neg2 b65) b11 b13 b72

theorem d7869 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 13 ∨ ¬ v 68 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c838 b2 (neg2 b65) b11 b13 (neg2 b68)

theorem d7870 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 13 ∨ v 15 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c839 b2 (neg2 b65) b11 b13 b15

theorem d7871 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 5 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c894 b5 (neg2 b65) b74 b75 b76

theorem d7872 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ ¬ v 68 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c895 b5 (neg2 b65) b74 b75 (neg2 b68)

theorem d7873 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ v 15 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c896 b5 (neg2 b65) b74 b75 b15

theorem d7875 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 67 ∨ v 5 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c898 b5 (neg2 b65) b74 (neg2 b67) (neg2 b68)

theorem d7877 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 74 ∨ v 13 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c900 b5 (neg2 b65) b74 b13 b76

theorem d7878 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 13 ∨ v 5 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c901 b5 (neg2 b65) b74 b13 (neg2 b68)

theorem d7879 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 13 ∨ v 5 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c902 b5 (neg2 b65) b74 b13 b15

theorem d7880 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 75 ∨ ¬ v 66 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c903 b5 (neg2 b65) (neg2 b66) b75 b76

theorem d7882 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 66 ∨ v 15 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c905 b5 (neg2 b65) (neg2 b66) b75 b15

theorem d7886 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 66 ∨ v 13 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c909 b5 (neg2 b65) (neg2 b66) b13 b76

theorem d7887 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 13 ∨ v 5 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c910 b5 (neg2 b65) (neg2 b66) b13 (neg2 b68)

theorem d7888 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 13 ∨ v 5 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c911 b5 (neg2 b65) (neg2 b66) b13 b15

theorem d7889 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 11 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c912 b5 (neg2 b65) b11 b75 b76

theorem d7890 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 11 ∨ v 5 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c913 b5 (neg2 b65) b11 b75 (neg2 b68)

theorem d7891 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 11 ∨ v 5 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c914 b5 (neg2 b65) b11 b75 b15

theorem d7892 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 67 ∨ v 11 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c915 b5 (neg2 b65) b11 (neg2 b67) b76

theorem d7894 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 11 ∨ v 5 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c917 b5 (neg2 b65) b11 (neg2 b67) b15

theorem d7895 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 11 ∨ v 5 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c918 b5 (neg2 b65) b11 b13 b76

theorem d7896 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 13 ∨ v 5 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c919 b5 (neg2 b65) b11 b13 (neg2 b68)

theorem d7897 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 13 ∨ v 5 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g9.c920 b5 (neg2 b65) b11 b13 b15

theorem d7898 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 79 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c975 b7 (neg2 b65) b78 b79 b80

theorem d7899 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 78 ∨ ¬ v 68 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c976 b7 (neg2 b65) b78 b79 (neg2 b68)

theorem d7900 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 78 ∨ v 15 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c977 b7 (neg2 b65) b78 b79 b15

theorem d7901 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 7 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c978 b7 (neg2 b65) b78 (neg2 b67) b80

theorem d7903 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 7 ∨ v 15 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c980 b7 (neg2 b65) b78 (neg2 b67) b15

theorem d7904 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 13 ∨ v 78 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c981 b7 (neg2 b65) b78 b13 b80

theorem d7905 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 13 ∨ v 7 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c982 b7 (neg2 b65) b78 b13 (neg2 b68)

theorem d7906 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 7 ∨ v 15 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c983 b7 (neg2 b65) b78 b13 b15

theorem d7909 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 66 ∨ v 7 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c986 b7 (neg2 b65) (neg2 b66) b79 b15

theorem d7915 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 13 ∨ v 7 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c992 b7 (neg2 b65) (neg2 b66) b13 b15

theorem d7916 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 7 ∨ v 79 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c993 b7 (neg2 b65) b11 b79 b80

theorem d7917 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 7 ∨ ¬ v 68 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c994 b7 (neg2 b65) b11 b79 (neg2 b68)

theorem d7918 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 7 ∨ v 15 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c995 b7 (neg2 b65) b11 b79 b15

theorem d7919 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 7 ∨ ¬ v 67 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c996 b7 (neg2 b65) b11 (neg2 b67) b80

theorem d7922 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 13 ∨ v 7 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c999 b7 (neg2 b65) b11 b13 b80

theorem d7924 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 13 ∨ v 7 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g10.c1001 b7 (neg2 b65) b11 b13 b15

theorem d7925 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3062 (neg2 b97) (neg2 b69) b3

theorem d7926 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3063 (neg2 b97) (neg2 b73) b17

theorem d7927 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3064 (neg2 b97) (neg2 b77) b25

theorem d7928 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3065 (neg2 b97) (neg2 b81) b33

theorem d7929 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3066 (neg2 b97) (neg2 b85) b41

theorem d7930 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3067 (neg2 b97) (neg2 b89) b49

theorem d7931 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr z)
  have b97 : v 97 := u1x0 (d7529 v h) 
  exact u3x3 h.g22.c3068 (neg2 b97) (neg2 b93) b57

theorem d7932 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g22.c3095 (neg2 b101) (neg2 b65) b2

theorem d7933 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr z)
  have b103 : ¬ v 103 := u1x0 (d7531 v h) 
  have b104 : ¬ v 104 := u1x0 (d7532 v h) 
  exact u4x4 h.g22.c3126 b101 b102 b103 b104

theorem d7934 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g22.c3128 (neg2 b105) (neg2 b65) b5

theorem d7935 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr z))
  have b108 : ¬ v 108 := u1x0 (d7534 v h) 
  exact u4x4 h.g22.c3159 b105 b106 b107 b108

theorem d7936 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g22.c3161 (neg2 b109) (neg2 b65) b7

theorem d7937 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g23.c3194 (neg2 b113) (neg2 b65) b1

theorem d7938 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ v 116 ∨ v 115 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : ¬ v 113 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g23.c3225 (neg2 b117) b113 b114 b115 b116

theorem d7939 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g23.c3227 (neg2 b118) (neg2 b65) b2

theorem d7940 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g23.c3260 (neg2 b123) (neg2 b65) b5

theorem d7942 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g24.c3351 (neg2 b137) (neg2 b65) b11

theorem d7943 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b141 : v 141 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g24.c3376 (neg2 b141) (neg2 b65) b13

theorem d7944 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g25.c3401 (neg2 b145) (neg2 b65) b15

theorem d7945 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g25.c3426 (neg2 b149) (neg2 b65) b1

theorem d7946 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g25.c3459 (neg2 b154) (neg2 b65) b2

theorem d7947 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g26.c3492 (neg2 b159) (neg2 b65) b5

theorem d7948 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b164 : v 164 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g26.c3525 (neg2 b164) (neg2 b65) b7

theorem d7949 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g27.c3583 (neg2 b173) (neg2 b65) b11

theorem d7950 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g27.c3608 (neg2 b177) (neg2 b65) b13

theorem d7951 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b181 : v 181 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g27.c3633 (neg2 b181) (neg2 b65) b15

theorem d7952 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b185 : v 185 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g28.c3658 (neg2 b185) (neg2 b65) b1

theorem d7953 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : v 190 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g28.c3691 (neg2 b190) (neg2 b65) b2

theorem d7954 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g28.c3724 (neg2 b195) (neg2 b65) b5

theorem d7955 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g29.c3757 (neg2 b200) (neg2 b65) b7

theorem d7956 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g29.c3815 (neg2 b209) (neg2 b65) b11

theorem d7957 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g30.c3840 (neg2 b213) (neg2 b65) b13

theorem d7958 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g30.c3865 (neg2 b217) (neg2 b65) b15

theorem d7959 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b221 : v 221 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g30.c3890 (neg2 b221) (neg2 b65) b1

theorem d7960 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b226 : v 226 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g31.c3923 (neg2 b226) (neg2 b65) b2

theorem d7961 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b231 : v 231 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g31.c3956 (neg2 b231) (neg2 b65) b5

theorem d7962 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b236 : v 236 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g31.c3989 (neg2 b236) (neg2 b65) b7

theorem d7963 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g32.c4047 (neg2 b245) (neg2 b65) b11

theorem d7964 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g32.c4072 (neg2 b249) (neg2 b65) b13

theorem d7965 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u3x3 h.g33.c4097 (neg2 b253) (neg2 b65) b15

theorem d7967 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 225 ∨ v 194 ∨ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4150 b3 (neg2 b117) b158 b194 (neg2 b225)

theorem d7969 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ ¬ v 189 ∨ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4152 b3 (neg2 b117) b158 (neg2 b189) b230

theorem d7972 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 158 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4155 b3 (neg2 b117) b158 b49 b230

theorem d7974 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 3 ∨ v 49 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4157 b3 (neg2 b117) b158 b49 b57

theorem d7984 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 41 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4167 b3 (neg2 b117) b41 b194 b230

theorem d7985 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 3 ∨ v 194 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4168 b3 (neg2 b117) b41 b194 (neg2 b225)

theorem d7986 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 41 ∨ v 57 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4169 b3 (neg2 b117) b41 b194 b57

theorem d7987 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 41 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4170 b3 (neg2 b117) b41 (neg2 b189) b230

theorem d7988 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 3 ∨ ¬ v 189 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4171 b3 (neg2 b117) b41 (neg2 b189) (neg2 b225)

theorem d7989 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 57 ∨ v 41 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4172 b3 (neg2 b117) b41 (neg2 b189) b57

theorem d7990 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4173 b3 (neg2 b117) b41 b49 b230

theorem d7991 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 3 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4174 b3 (neg2 b117) b41 b49 (neg2 b225)

theorem d7992 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 57 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4175 b3 (neg2 b117) b41 b49 b57

theorem d7993 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ v 199 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4230 b17 (neg2 b117) b163 b199 b235

theorem d7994 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 17 ∨ v 163 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4231 b17 (neg2 b117) b163 b199 (neg2 b225)

theorem d7995 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 163 ∨ v 199 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4232 b17 (neg2 b117) b163 b199 b57

theorem d7996 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 17 ∨ v 235 ∨ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4233 b17 (neg2 b117) b163 (neg2 b189) b235

theorem d7998 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 17 ∨ v 57 ∨ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4235 b17 (neg2 b117) b163 (neg2 b189) b57

theorem d7999 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 235 ∨ v 17 ∨ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g33.c4236 b17 (neg2 b117) b163 b49 b235

theorem d8000 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 49 ∨ v 163 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4237 b17 (neg2 b117) b163 b49 (neg2 b225)

theorem d8001 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 57 ∨ v 163 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4238 b17 (neg2 b117) b163 b49 b57

theorem d8004 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 57 ∨ v 199 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4241 b17 (neg2 b117) (neg2 b153) b199 b57

theorem d8008 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 17 ∨ v 235 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4245 b17 (neg2 b117) (neg2 b153) b49 b235

theorem d8009 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 153 ∨ v 49 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4246 b17 (neg2 b117) (neg2 b153) b49 (neg2 b225)

theorem d8010 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 153 ∨ v 49 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4247 b17 (neg2 b117) (neg2 b153) b49 b57

theorem d8011 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 235 ∨ v 199 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4248 b17 (neg2 b117) b41 b199 b235

theorem d8012 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 17 ∨ v 199 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4249 b17 (neg2 b117) b41 b199 (neg2 b225)

theorem d8013 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 57 ∨ v 17 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4250 b17 (neg2 b117) b41 b199 b57

theorem d8014 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 235 ∨ v 41 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4251 b17 (neg2 b117) b41 (neg2 b189) b235

theorem d8016 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 57 ∨ ¬ v 189 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4253 b17 (neg2 b117) b41 (neg2 b189) b57

theorem d8017 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 235 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4254 b17 (neg2 b117) b41 b49 b235

theorem d8018 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 17 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4255 b17 (neg2 b117) b41 b49 (neg2 b225)

theorem d8019 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 57 ∨ v 49 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4256 b17 (neg2 b117) b41 b49 b57

theorem d8020 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 168 ∨ v 204 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4311 b25 (neg2 b117) b168 b204 b240

theorem d8021 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 204 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4312 b25 (neg2 b117) b168 b204 (neg2 b225)

theorem d8022 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 204 ∨ v 25 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4313 b25 (neg2 b117) b168 b204 b57

theorem d8023 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 240 ∨ ¬ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4314 b25 (neg2 b117) b168 (neg2 b189) b240

theorem d8024 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 25 ∨ ¬ v 189 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4315 b25 (neg2 b117) b168 (neg2 b189) (neg2 b225)

theorem d8025 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 25 ∨ ¬ v 189 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4316 b25 (neg2 b117) b168 (neg2 b189) b57

theorem d8026 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 240 ∨ v 25 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4317 b25 (neg2 b117) b168 b49 b240

theorem d8027 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 25 ∨ v 49 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4318 b25 (neg2 b117) b168 b49 (neg2 b225)

theorem d8028 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 168 ∨ v 49 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4319 b25 (neg2 b117) b168 b49 b57

theorem d8030 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 204 ∨ ¬ v 153 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4321 b25 (neg2 b117) (neg2 b153) b204 (neg2 b225)

theorem d8031 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 204 ∨ ¬ v 153 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4322 b25 (neg2 b117) (neg2 b153) b204 b57

theorem d8035 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 240 ∨ ¬ v 153 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4326 b25 (neg2 b117) (neg2 b153) b49 b240

theorem d8037 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 57 ∨ v 49 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4328 b25 (neg2 b117) (neg2 b153) b49 b57

theorem d8038 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 25 ∨ v 41 ∨ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4329 b25 (neg2 b117) b41 b204 b240

theorem d8039 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 25 ∨ ¬ v 225 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4330 b25 (neg2 b117) b41 b204 (neg2 b225)

theorem d8040 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 25 ∨ v 41 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4331 b25 (neg2 b117) b41 b204 b57

theorem d8041 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 25 ∨ v 41 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4332 b25 (neg2 b117) b41 (neg2 b189) b240

theorem d8043 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 57 ∨ v 41 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4334 b25 (neg2 b117) b41 (neg2 b189) b57

theorem d8044 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 25 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4335 b25 (neg2 b117) b41 b49 b240

theorem d8045 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 25 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4336 b25 (neg2 b117) b41 b49 (neg2 b225)

theorem d8046 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 57 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u5x5 h.g34.c4337 b25 (neg2 b117) b41 b49 b57

theorem d8047 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6398 (neg2 b257) (neg2 b122) b2

theorem d8048 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6399 (neg2 b257) (neg2 b127) b5

end Cached8101.EightSquare
