import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup44

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d19470 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 3 ∨ v 18 ∨ v 60 ∨ ¬ v 68 ∨ v 544 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u8x8 (d15638 v h) b3 b4 (neg2 b323) b544 (neg2 b68) (neg2 b73) b60 b18

theorem d19475 (v : Nat → Prop) (h : Inputs v) : v 331 ∨ v 2 ∨ v 26 ∨ v 411 ∨ ¬ v 69 ∨ v 283 ∨ ¬ v 101 ∨ v 333 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b331 : ¬ v 331 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14117 v h) b26 b331 b283 b2 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)

theorem d19476 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 35 ∨ ¬ v 69 ∨ ¬ v 7 ∨ v 208 ∨ v 19 ∨ v 612 ∨ v 2 ∨ v 575 ∨ v 444 ∨ v 3 ∨ v 539 ∨ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u14x14 (d13710 v h) b413 b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)

theorem d19477 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 4 ∨ v 34 ∨ v 19 ∨ v 575 ∨ ¬ v 378 ∨ v 20 ∨ v 571 ∨ ¬ v 17 ∨ v 507 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 35 ∨ v 8 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u19x19 (d14291 v h) (neg2 b378) (neg2 b138) b21 b575 (neg2 b476) b8 b20 b571 b4 b34 b507 (neg2 b62) (neg2 b102) b35 (neg2 b75) b19 (neg2 b3) (neg2 b17) (neg2 b93)

theorem d19484 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 2 ∨ v 142 ∨ v 78 ∨ v 159 ∨ v 144 ∨ v 34 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u11x11 (d13958 v h) b78 (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b157 b142

theorem d19494 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 81 ∨ v 253 ∨ v 10 ∨ ¬ v 20 ∨ v 21 ∨ v 257 ∨ v 258 ∨ v 252 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d15018 v h) b81 b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258

theorem d19495 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 94 ∨ ¬ v 69 ∨ v 153 ∨ v 26 ∨ v 580 ∨ v 4 ∨ v 576 ∨ v 544 ∨ v 579 ∨ v 99 ∨ v 18 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u14x14 (d15087 v h) b26 b4 b579 b576 b580 (neg2 b29) b99 (neg2 b94) (neg2 b21) b153 b544 (neg2 b62) b18 (neg2 b69)

theorem d19505 (v : Nat → Prop) (h : Inputs v) : v 283 ∨ v 331 ∨ v 285 ∨ v 286 ∨ v 334 ∨ v 34 ∨ v 411 ∨ v 333 ∨ ¬ v 88 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b283 : ¬ v 283 := fun z => rejected (Or.inl z)
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u11x11 (d14354 v h) (neg2 b88) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60

theorem d19506 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 10 ∨ v 18 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u7x7 (d15152 v h) (neg2 b27) b6 b10 (neg2 b476) b33 b18 (neg2 b69)

theorem d19523 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 8 ∨ v 182 ∨ v 177 ∨ v 5 ∨ v 79 ∨ v 100 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d19526 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 94 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr z))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u4x4 (d14810 v h) b29 (neg2 b101) (neg2 b94) b242

theorem d19530 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 8 ∨ ¬ v 3 ∨ v 20 ∨ v 87 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u9x9 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)

theorem d19533 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 35 ∨ v 4 ∨ v 19 ∨ v 34 ∨ ¬ v 138 ∨ ¬ v 3 ∨ v 8 ∨ v 571 ∨ v 575 ∨ v 444 ∨ v 411 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 17 ∨ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u17x17 (d13701 v h) b411 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b35 b8 b444 b576 (neg2 b62) b612 (neg2 b102) (neg2 b17) (neg2 b93)

theorem d19539 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 4 ∨ v 507 ∨ v 411 ∨ v 543 ∨ ¬ v 444 ∨ v 10 ∨ v 35 ∨ v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u11x11 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 b35 (neg2 b62) b507 (neg2 b69)

theorem d19544 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 35 ∨ v 444 ∨ v 5 ∨ v 291 ∨ ¬ v 84 ∨ v 443 ∨ ¬ v 102 ∨ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14126 v h) (neg2 b411) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)

theorem d19561 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 13 ∨ v 79 ∨ ¬ v 35 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u7x7 (d14986 v h) b13 (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)

theorem d19565 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 217 ∨ v 8 ∨ v 20 ∨ v 222 ∨ ¬ v 17 ∨ v 218 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u11x11 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b218 b20 (neg2 b3) b8 (neg2 b17) b223

theorem d19570 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 7 ∨ v 8 ∨ v 101 ∨ v 212 ∨ v 217 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  exact u10x10 (d14247 v h) b101 b7 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212

theorem d19573 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ ¬ v 21 ∨ v 118 ∨ v 25 ∨ ¬ v 29 ∨ v 58 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u8x8 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)

theorem d19575 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 25 ∨ v 119 ∨ v 33 ∨ v 91 ∨ v 124 ∨ ¬ v 27 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u10x10 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91

theorem d19578 (v : Nat → Prop) (h : Inputs v) : v 610 ∨ ¬ v 275 ∨ v 207 ∨ v 580 ∨ v 582 ∨ v 25 ∨ v 608 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : ¬ v 610 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d19580 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 33 ∨ v 10 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u6x6 (d15148 v h) b4 b10 (neg2 b476) b33 b18 (neg2 b69)

theorem d19581 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 60 ∨ ¬ v 379 ∨ v 8 ∨ v 544 ∨ v 508 ∨ v 10 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14451 v h) b4 b508 (neg2 b379) b10 (neg2 b62) b544 b507 b8 (neg2 b85) b60

theorem d19582 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 8 ∨ v 544 ∨ v 63 ∨ v 10 ∨ v 60 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d14484 v h) b63 b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60

theorem d19587 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 38 ∨ v 37 ∨ v 614 ∨ v 586 ∨ ¬ v 64 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  exact u9x9 (d15712 v h) (neg2 b64) b38 b614 b586 (neg2 b299) b37 b583 b242 b241

theorem d19590 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 157 ∨ v 179 ∨ v 5 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 69 ∨ v 257 ∨ v 508 ∨ v 443 ∨ v 444 ∨ v 159 ∨ v 21 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u19x19 (d13934 v h) (neg2 b15) b35 (neg2 b75) (neg2 b73) b34 (neg2 b57) (neg2 b2) b179 b21 b159 b508 (neg2 b102) b443 b444 b157 (neg2 b18) b257 b5 (neg2 b69)

theorem d19593 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 7 ∨ v 18 ∨ v 148 ∨ ¬ v 2 ∨ v 159 ∨ v 149 ∨ ¬ v 20 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d19594 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 149 ∨ v 159 ∨ v 18 ∨ v 148 ∨ v 78 ∨ ¬ v 20 ∨ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d19601 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 78 ∨ ¬ v 101 ∨ v 333 ∨ v 285 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d19602 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 92 ∨ v 78 ∨ v 34 ∨ v 159 ∨ v 154 ∨ ¬ v 27 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92

theorem d19603 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 78 ∨ v 157 ∨ v 159 ∨ v 154 ∨ ¬ v 27 ∨ v 34 ∨ ¬ v 35 ∨ v 152 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14173 v h) b78 b152 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)

theorem d19604 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 4 ∨ v 154 ∨ ¬ v 94 ∨ v 152 ∨ v 286 ∨ ¬ v 85 ∨ v 334 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14167 v h) (neg2 b94) b152 b154 b334 b286 b26 b90 (neg2 b85) b4 (neg2 b62)

theorem d19620 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 89 ∨ v 576 ∨ v 313 ∨ ¬ v 102 ∨ v 575 ∨ v 361 ∨ v 39 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14176 v h) b39 b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)

theorem d19632 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 88 ∨ v 263 ∨ ¬ v 27 ∨ v 10 ∨ v 29 ∨ v 253 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u10x10 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)

theorem d19633 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 8 ∨ ¬ v 6 ∨ v 217 ∨ v 101 ∨ v 7 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u10x10 (d13595 v h) b101 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d19642 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 289 ∨ v 337 ∨ v 339 ∨ v 291 ∨ ¬ v 84 ∨ ¬ v 102 ∨ v 444 ∨ v 443 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d19649 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 58 ∨ ¬ v 101 ∨ v 149 ∨ ¬ v 29 ∨ v 243 ∨ v 18 ∨ v 4 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u12x12 (d15143 v h) b22 b58 b4 b149 (neg2 b29) (neg2 b101) b243 b330 b282 (neg2 b73) b18 (neg2 b69)

theorem d19651 (v : Nat → Prop) (h : Inputs v) : v 310 ∨ ¬ v 92 ∨ v 544 ∨ ¬ v 85 ∨ v 12 ∨ v 355 ∨ v 307 ∨ v 543 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : ¬ v 310 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14175 v h) (neg2 b92) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)

theorem d19666 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 8 ∨ v 79 ∨ ¬ v 3 ∨ v 538 ∨ v 530 ∨ ¬ v 380 ∨ ¬ v 382 ∨ v 6 ∨ v 183 ∨ ¬ v 64 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u14x14 (d15371 v h) (neg2 b8) (neg2 b64) b183 (neg2 b41) b63 (neg2 b36) b538 b530 (neg2 b3) b6 (neg2 b382) (neg2 b380) (neg2 b72) b79

theorem d19679 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 85 ∨ v 543 ∨ v 544 ∨ v 358 ∨ v 310 ∨ v 22 ∨ ¬ v 78 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d19682 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 364 ∨ v 39 ∨ v 316 ∨ v 580 ∨ ¬ v 94 ∨ ¬ v 86 ∨ ¬ v 81 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u11x11 (d14771 v h) (neg2 b81) (neg2 b86) b580 (neg2 b94) b316 b364 b360 b312 b39 b23 b579

theorem d19685 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 252 ∨ ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 81 ∨ v 10 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d15142 v h) (neg2 b123) (neg2 b27) (neg2 b6) b81 b10 (neg2 b29) (neg2 b62) b252 (neg2 b69)

theorem d19698 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 586 ∨ v 583 ∨ v 37 ∨ ¬ v 63 ∨ v 614 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u7x7 (d15375 v h) b37 (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583

theorem d19699 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ v 33 ∨ v 612 ∨ v 584 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d15352 v h) (neg2 b323) b584 (neg2 b275) b612 (neg2 b75) b33

theorem d19701 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 584 ∨ v 614 ∨ v 586 ∨ v 612 ∨ v 583 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u9x9 (d15692 v h) b34 b614 b586 b612 b584 (neg2 b281) b583 b242 b241

theorem d19702 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ v 620 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 564 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u8x8 (d15874 v h) (neg2 b275) b333 b564 b620 b331 b49 b330 (neg2 b329)

theorem d19710 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 61 ∨ v 586 ∨ v 35 ∨ v 34 ∨ v 583 ∨ v 614 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  exact u8x8 (d15743 v h) b35 b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241

theorem d19712 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 9 ∨ v 102 ∨ v 247 ∨ v 81 ∨ v 10 ∨ ¬ v 2 ∨ v 252 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d15069 v h) b102 b9 (neg2 b4) b81 b10 (neg2 b62) b252 (neg2 b2) b247

theorem d19714 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d15111 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)

theorem d19724 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 275 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 614 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d15553 v h) (neg2 b63) (neg2 b20) (neg2 b36) b614 (neg2 b347) (neg2 b275) (neg2 b444) b33

theorem d19752 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ ¬ v 81 ∨ v 33 ∨ v 328 ∨ v 373 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u8x8 (d15040 v h) (neg2 b81) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)

theorem d19754 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ ¬ v 63 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d14395 v h) (neg2 b620) (neg2 b63) (neg2 b21) (neg2 b62) (neg2 b20)

theorem d19757 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 25 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 327 ∨ ¬ v 84 ∨ v 279 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u8x8 (d14259 v h) (neg2 b101) b1 (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)

theorem d19760 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 508 ∨ v 507 ∨ v 60 ∨ ¬ v 379 ∨ v 8 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60

theorem d19763 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 339 ∨ ¬ v 58 ∨ v 5 ∨ v 443 ∨ v 27 ∨ ¬ v 101 ∨ v 444 ∨ v 291 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14136 v h) (neg2 b58) b27 (neg2 b87) b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5

theorem d19771 (v : Nat → Prop) (h : Inputs v) : v 339 ∨ ¬ v 84 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 101 ∨ v 291 ∨ v 443 ∨ v 5 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : ¬ v 339 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)

theorem d19774 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 328 ∨ ¬ v 58 ∨ v 280 ∨ v 327 ∨ v 279 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u8x8 (d14220 v h) b1 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)

theorem d19775 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 102 ∨ ¬ v 84 ∨ v 291 ∨ v 339 ∨ v 5 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u11x11 (d14102 v h) (neg2 b79) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)

theorem d19778 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 304 ∨ v 351 ∨ v 303 ∨ ¬ v 63 ∨ v 508 ∨ v 9 ∨ v 507 ∨ v 352 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d15028 v h) (neg2 b63) b9 b508 b304 b352 b351 b303 (neg2 b62) b507 (neg2 b84)

theorem d19779 (v : Nat → Prop) (h : Inputs v) : v 292 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 84 ∨ v 339 ∨ v 5 ∨ v 444 ∨ v 443 ∨ v 291 ∨ v 340 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : ¬ v 292 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u11x11 (d14112 v h) (neg2 b79) b340 b292 b339 b291 b19 b443 b444 (neg2 b62) b5 (neg2 b84)

theorem d19782 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 548 ∨ ¬ v 377 ∨ v 19 ∨ v 443 ∨ v 444 ∨ v 508 ∨ ¬ v 86 ∨ v 21 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u11x11 (d13584 v h) (neg2 b377) b576 b548 b508 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)

theorem d19791 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 2 ∨ v 217 ∨ v 212 ∨ v 8 ∨ v 101 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u8x8 (d14808 v h) b101 b7 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212

theorem d19799 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 63 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d14227 v h) (neg2 b540) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)

theorem d19804 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 437 ∨ v 60 ∨ ¬ v 3 ∨ ¬ v 381 ∨ ¬ v 39 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d15846 v h) (neg2 b39) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)

theorem d19813 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 281 ∨ v 10 ∨ ¬ v 33 ∨ ¬ v 20 ∨ v 414 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u11x11 (d15761 v h) (neg2 b36) (neg2 b281) (neg2 b44) b414 (neg2 b20) b10 (neg2 b68) (neg2 b444) b60 (neg2 b33) b18

theorem d19831 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 24 ∨ v 339 ∨ ¬ v 101 ∨ v 27 ∨ v 444 ∨ v 21 ∨ v 257 ∨ v 20 ∨ v 291 ∨ v 443 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u16x16 (d14078 v h) b24 (neg2 b73) b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 b35 (neg2 b101) b257 (neg2 b93)

theorem d19841 (v : Nat → Prop) (h : Inputs v) : v 352 ∨ v 9 ∨ ¬ v 84 ∨ ¬ v 58 ∨ v 304 ∨ v 351 ∨ v 508 ∨ v 507 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b352 : ¬ v 352 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14923 v h) (neg2 b58) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)

theorem d19843 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 7 ∨ v 8 ∨ v 94 ∨ ¬ v 6 ∨ v 297 ∨ v 345 ∨ v 217 ∨ v 298 ∨ v 346 ∨ v 475 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b295 : ¬ v 295 := u1x0 (d17288 v h) 
  have b342 : ¬ v 342 := u1x0 (d17297 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b294 : ¬ v 294 := u1x0 (d17287 v h) 
  have b343 : ¬ v 343 := u1x0 (d17298 v h) 
  exact u18x18 (d13818 v h) b7 b217 b94 b346 b298 b345 b297 b8 b343 b342 b295 b294 (neg2 b72) (neg2 b57) b475 (neg2 b5) (neg2 b6) (neg2 b84)

theorem d19844 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 369 ∨ ¬ v 84 ∨ v 367 ∨ ¬ v 13 ∨ ¬ v 85 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  exact u8x8 (d14421 v h) b369 (neg2 b365) (neg2 b14) b367 (neg2 b13) b366 (neg2 b85) (neg2 b84)

theorem d19846 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 35 ∨ v 444 ∨ v 443 ∨ v 291 ∨ v 5 ∨ v 339 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d14132 v h) (neg2 b81) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)

theorem d19848 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 95 ∨ ¬ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b369 : v 369 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u5x5 (d14422 v h) (neg2 b369) (neg2 b95) (neg2 b36) (neg2 b20) (neg2 b93)

theorem d19849 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 5 ∨ v 94 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 138 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u11x11 (d13793 v h) b138 b80 b94 b8 (neg2 b72) (neg2 b57) (neg2 b18) (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d19850 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 217 ∨ v 8 ∨ v 7 ∨ v 94 ∨ v 212 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d19856 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 35 ∨ v 232 ∨ ¬ v 5 ∨ v 34 ∨ v 81 ∨ v 9 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : v 285 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u10x10 (d14558 v h) (neg2 b285) (neg2 b35) b34 (neg2 b36) b81 b9 (neg2 b5) (neg2 b476) b232 (neg2 b69)

theorem d19861 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d14115 v h) (neg2 b64) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)

theorem d19862 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d14191 v h) (neg2 b65) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)

theorem d19869 (v : Nat → Prop) (h : Inputs v) : v 397 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29 ∨ v 385 ∨ ¬ v 7 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 379 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : ¬ v 397 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u12x12 (d15574 v h) (neg2 b7) (neg2 b34) (neg2 b26) (neg2 b8) b385 (neg2 b29) b397 (neg2 b36) (neg2 b379) (neg2 b376) (neg2 b10) b59

theorem d19879 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 44 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u9x9 (d15987 v h) b329 (neg2 b3) (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b44) (neg2 b58) b60

theorem d19897 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 576 ∨ v 19 ∨ ¬ v 323 ∨ v 548 ∨ v 17 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u8x8 (d16234 v h) b17 b19 (neg2 b287) b576 b548 (neg2 b323) (neg2 b75) (neg2 b58)

theorem d19910 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ ¬ v 8 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u6x6 (d16332 v h) (neg2 b275) (neg2 b36) (neg2 b8) (neg2 b323) b508 b60

theorem d19912 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 385 ∨ ¬ v 35 ∨ ¬ v 7 ∨ v 59 ∨ ¬ v 34 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d16336 v h) (neg2 b34) (neg2 b7) (neg2 b51) (neg2 b35) b385 (neg2 b36) b59 (neg2 b376)

theorem d19915 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 88 ∨ v 37 ∨ v 349 ∨ ¬ v 102 ∨ v 351 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u7x7 (d16380 v h) b37 (neg2 b88) b351 (neg2 b102) (neg2 b347) b349 b348

theorem d19919 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 88 ∨ v 37 ∨ ¬ v 102 ∨ v 303 ∨ v 301 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u7x7 (d16402 v h) b37 (neg2 b88) b301 b300 (neg2 b299) b303 (neg2 b102)

theorem d19920 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 94 ∨ ¬ v 6 ∨ v 8 ∨ v 87 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  exact u9x9 (d16403 v h) b87 (neg2 b72) (neg2 b57) b80 b7 (neg2 b6) b94 (neg2 b5) b8

theorem d19921 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 347 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d16446 v h) (neg2 b36) b347 (neg2 b19) (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)

theorem d19922 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 63 ∨ v 19 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 86 ∨ v 444 ∨ v 17 ∨ v 373 ∨ ¬ v 378 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u12x12 (d16453 v h) (neg2 b63) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)

theorem d19924 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u4x4 (d16465 v h) b208 b207 b29 (neg2 b75)

theorem d19925 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ ¬ v 445 ∨ ¬ v 20 ∨ v 537 ∨ v 517 ∨ ¬ v 60 ∨ v 63 ∨ ¬ v 102 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u11x11 (d16470 v h) (neg2 b36) b614 b537 b517 b63 (neg2 b445) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)

theorem d19926 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 61 ∨ v 444 ∨ v 373 ∨ v 19 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u10x10 (d16482 v h) (neg2 b61) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)

theorem d19932 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 23 ∨ v 534 ∨ ¬ v 381 ∨ ¬ v 20 ∨ v 63 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d16500 v h) (neg2 b23) (neg2 b42) (neg2 b36) b534 b63 (neg2 b20) (neg2 b381) (neg2 b18)

theorem d19933 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 610 ∨ v 208 ∨ v 207 ∨ ¬ v 33 ∨ v 614 ∨ v 608 ∨ v 612 ∨ ¬ v 25 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u11x11 (d16505 v h) b208 b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)

theorem d19934 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 533 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 20 ∨ ¬ v 381 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d16507 v h) (neg2 b23) (neg2 b50) (neg2 b36) b533 b63 (neg2 b20) (neg2 b381) (neg2 b18)

theorem d19938 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 576 ∨ ¬ v 20 ∨ v 63 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u9x9 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b18)

theorem d19941 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 275 ∨ v 33 ∨ ¬ v 58 ∨ v 584 ∨ ¬ v 21 ∨ v 612 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u9x9 (d16581 v h) (neg2 b550) b584 b33 b508 b612 (neg2 b21) (neg2 b275) (neg2 b58) (neg2 b75)

theorem d19958 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 465 ∨ ¬ v 18 ∨ ¬ v 34 ∨ v 61 ∨ ¬ v 380 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d16670 v h) (neg2 b38) b465 (neg2 b34) (neg2 b36) (neg2 b52) b61 (neg2 b380) (neg2 b18)

theorem d19964 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 323 ∨ ¬ v 63 ∨ v 33 ∨ v 37 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u7x7 (d16695 v h) b33 (neg2 b63) b37 (neg2 b323) (neg2 b299) b583 (neg2 b75)

theorem d20000 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 33 ∨ ¬ v 20 ∨ v 58 ∨ v 123 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u8x8 (d16960 v h) b98 b33 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)

theorem d20012 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 335 ∨ v 390 ∨ ¬ v 508 ∨ v 5 ∨ v 61 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inl z))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d17032 v h) b335 b5 b390 (neg2 b508) (neg2 b44) b61 (neg2 b36) b17

theorem d20014 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 98 ∨ v 91 ∨ v 58 ∨ v 124 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u11x11 (d17035 v h) b58 b98 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)

theorem d20017 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 7 ∨ ¬ v 69 ∨ v 208 ∨ v 78 ∨ ¬ v 20 ∨ v 34 ∨ v 8 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u12x12 (d17043 v h) b208 b158 (neg2 b75) (neg2 b73) b58 b78 b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)

theorem d20032 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 79 ∨ v 187 ∨ v 189 ∨ ¬ v 23 ∨ ¬ v 19 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u8x8 (d17252 v h) (neg2 b21) (neg2 b23) (neg2 b19) (neg2 b74) b79 (neg2 b29) b189 b187

theorem d20033 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 508 ∨ v 152 ∨ v 154 ∨ v 243 ∨ ¬ v 29 ∨ v 192 ∨ ¬ v 93 ∨ ¬ v 376 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 27 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b79 : v 79 := u21x0 (d18552 v h) b152 (neg2 b508) b394 b390 b386 b375 b393 b389 b385 b374 b192 (neg2 b376) b177 b154 b194 b179 (neg2 b29) (neg2 b27) b5 (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b35 : v 35 := u10x0 (d19775 v h) (neg2 b79) b19 (neg2 b102) (neg2 b84) b291 b339 b5 b443 b444
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d20034 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 3 ∨ v 58 ∨ ¬ v 27 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u17x0 (d20033 v h) (neg2 b508) b152 b154 b243 (neg2 b29) b192 (neg2 b93) (neg2 b376) b17 (neg2 b84) (neg2 b27) b443 b444 b19 b5 (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b540 : ¬ v 540 := u4x0 (d19799 v h) (neg2 b63) (neg2 b20) (neg2 b21)
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d20035 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 508 ∨ v 243 ∨ ¬ v 29 ∨ v 575 ∨ v 507 ∨ ¬ v 93 ∨ v 177 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d20036 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 58 ∨ ¬ v 27 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b507 : ¬ v 507 := u4x0 (d19219 v h) (neg2 b173) b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b508 : ¬ v 508 := u11x0 (d20034 v h) b3 b58 (neg2 b27) b443 (neg2 b20) b444 b19 b5 (neg2 b18) (neg2 b9)
  have b21 : v 21 := u13x0 (d20035 v h) b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 b5 (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d20037 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 508 ∨ v 11 ∨ v 59 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 27 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b380 : ¬ v 380 := u5x1 (d9722 v h) b59 b11 b401 b402
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b35 : v 35 := u10x0 (d19642 v h) b289 b337 b339 b291 (neg2 b84) (neg2 b102) b444 b443 b5
  exact u4x4 (d19861 v h) (neg2 b64) (neg2 b35) (neg2 b508) (neg2 b27)

theorem d20038 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 25 ∨ ¬ v 29 ∨ v 118 ∨ v 208 ∨ ¬ v 69 ∨ v 58 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  exact u7x7 (d19573 v h) b98 (neg2 b21) b118 b25 (neg2 b29) b58 (neg2 b69)

theorem d20039 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u7x0 (d18644 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b507 : ¬ v 507 := u4x0 (d19219 v h) (neg2 b173) b208 b207
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b3 : v 3 := u10x0 (d20036 v h) b58 (neg2 b27) b443 (neg2 b20) b444 b19 b5 (neg2 b18) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b117 : v 117 := u5x0 (d18940 v h) b25 b118 b119 b58
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b21 : ¬ v 21 := u8x0 (d20038 v h) b25 (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b508 : v 508 := u13x1 (d20035 v h) b21 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 b5 (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : v 576 := u13x0 (d20037 v h) (neg2 b508) b11 b59 (neg2 b102) (neg2 b93) b17 (neg2 b84) (neg2 b27) b443 b444 b19 b5
  exact u3x3 h.g35.c3062 (neg2 b576) (neg2 b63) b21

theorem d20040 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b378 : ¬ v 378 := u2x1 (d17453 v h) (neg2 b443)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  exact u3x3 (d15835 v h) b378 b70 b69

theorem d20041 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 3 ∨ ¬ v 444 ∨ v 70 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u6x0 (d18359 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b18)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  exact u3x3 h.g24.c2183 (neg2 b413) (neg2 b275) b3

theorem d20042 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 508 ∨ v 3 ∨ ¬ v 444 ∨ v 70 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b60 : v 60 := u6x3 (d15407 v h) b3 b508 (neg2 b58) b10 b33
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b63 : ¬ v 63 := u4x1 (d19060 v h) (neg2 b26) (neg2 b444) (neg2 b18)
  have b21 : v 21 := u8x4 (d19938 v h) b548 b576 (neg2 b20) b63 (neg2 b17) (neg2 b68) (neg2 b18)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  exact u4x4 (d16199 v h) b33 (neg2 b275) (neg2 b323) b508

theorem d20046 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 33 ∨ v 612 ∨ ¬ v 101 ∨ v 327 ∨ v 279 ∨ ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 508 ∨ v 3 ∨ v 34 ∨ ¬ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b1 : ¬ v 1 := u4x0 h.g1.c88 (neg2 b9) (neg2 b33) (neg2 b37)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b275 : ¬ v 275 := u6x0 (d18788 v h) b277 b280 b279 b3 (neg2 b85)
  have b323 : ¬ v 323 := u6x3 (d18790 v h) b325 b328 b3 (neg2 b85) b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d20047 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 7 ∨ v 2 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u9x9 (d17212 v h) b59 b394 b386 (neg2 b18) b2 b7 (neg2 b378) (neg2 b20) (neg2 b376)

theorem d20050 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 2 ∨ ¬ v 60 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 27 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d20051 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 59 ∨ v 17 ∨ v 576 ∨ v 548 ∨ ¬ v 61 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d20052 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 325 ∨ v 7 ∨ ¬ v 37 ∨ v 243 ∨ v 327 ∨ ¬ v 85 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 17 ∨ v 3 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b328 : v 328 := u6x1 (d18790 v h) b325 b3 (neg2 b323) (neg2 b85) b327
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b53 : v 53 := u3x1 (d18811 v h) (neg2 b104) b243
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u3x3 (d18672 v h) (neg2 b53) (neg2 b37) (neg2 b52)

theorem d20053 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ ¬ v 102 ∨ v 243 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b60 : ¬ v 60 := u11x0 (d20051 v h) (neg2 b29) (neg2 b68) (neg2 b58) b59 b17 b576 b548 (neg2 b61) b5 (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b101 : ¬ v 101 := u15x3 (d20046 v h) b60 (neg2 b33) b612 b327 b279 (neg2 b102) (neg2 b29) (neg2 b68) (neg2 b58) b508 b3 b34 (neg2 b444) (neg2 b9)
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g1.c88 (neg2 b9) (neg2 b33) (neg2 b37)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b323 : ¬ v 323 := u12x0 (d20052 v h) b325 b7 (neg2 b37) b243 b327 (neg2 b85) (neg2 b68) (neg2 b378) b17 b3 (neg2 b444)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b2 : v 2 := u7x2 (d20047 v h) b323 b7 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b544 : v 544 := u8x2 (d18422 v h) b3 b154 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b43) (neg2 b44)
  exact u2x2 (d18698 v h) (neg2 b544) b8

theorem d20054 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 243 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b60 : ¬ v 60 := u11x0 (d20051 v h) (neg2 b29) (neg2 b68) (neg2 b58) b59 b17 b576 b548 (neg2 b61) b5 (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b612 : v 612 := u11x0 (d20053 v h) (neg2 b102) b243 (neg2 b29) (neg2 b68) (neg2 b58) b3 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b26 : ¬ v 26 := u11x1 (d18596 v h) (neg2 b35) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b31 : ¬ v 31 := u11x0 (d18560 v h) (neg2 b35) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b102) (neg2 b29) (neg2 b27) b576 (neg2 b6) (neg2 b9)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  exact u8x8 (d18422 v h) b3 b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)

theorem d20055 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : ¬ v 102 := u10x0 (d20054 v h) b243 (neg2 b29) (neg2 b68) (neg2 b58) b3 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 (d18795 v h) b243 b102

theorem d20056 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u11x0 (d20051 v h) (neg2 b29) (neg2 b68) (neg2 b58) b59 b17 b576 b548 (neg2 b61) b5 (neg2 b9)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  exact u9x9 (d20055 v h) b243 (neg2 b29) (neg2 b9) (neg2 b68) (neg2 b58) b3 b5 (neg2 b18) (neg2 b6)

theorem d20057 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 612 ∨ v 243 ∨ v 327 ∨ v 279 ∨ ¬ v 102 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 17 ∨ v 508 ∨ v 3 ∨ v 34 ∨ ¬ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g1.c88 (neg2 b9) (neg2 b33) (neg2 b37)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b323 : ¬ v 323 := u12x0 (d20052 v h) b325 b7 (neg2 b37) b243 b327 (neg2 b85) (neg2 b68) (neg2 b378) b17 b3 (neg2 b444)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b280 : v 280 := u6x2 (d18788 v h) (neg2 b275) b277 b279 b3 (neg2 b85)
  have b45 : ¬ v 45 := u3x2 (d18688 v h) (neg2 b44) (neg2 b37)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  exact u3x3 (d18845 v h) b45 (neg2 b103) b243

theorem d20061 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 26 ∨ ¬ v 68 ∨ v 63 ∨ v 21 ∨ ¬ v 58 ∨ v 59 ∨ v 17 ∨ v 34 ∨ ¬ v 61 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b347 : ¬ v 347 := u7x0 (d16496 v h) (neg2 b275) b19 (neg2 b61) b21 b17 (neg2 b68)
  have b42 : ¬ v 42 := u4x2 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b43)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d20062 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 93 ∨ ¬ v 68 ∨ v 63 ∨ v 21 ∨ ¬ v 58 ∨ v 59 ∨ v 17 ∨ v 34 ∨ v 576 ∨ v 548 ∨ ¬ v 61 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b323 : v 323 := u12x0 (d20061 v h) (neg2 b26) (neg2 b68) b63 b21 (neg2 b58) b59 b17 b34 (neg2 b61) b19 b5
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d20063 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 102 ∨ v 29 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 17 ∨ v 508 ∨ v 3 ∨ v 34 ∨ ¬ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b26 : ¬ v 26 := u14x0 (d20062 v h) (neg2 b93) (neg2 b68) b63 b21 (neg2 b58) b59 b17 b34 b576 b548 (neg2 b61) b19 b5
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b612 : v 612 := u14x1 (d20057 v h) b60 b243 b327 b279 (neg2 b102) (neg2 b68) (neg2 b58) b17 b508 b3 b34 (neg2 b444) (neg2 b9)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b92 : v 92 := u8x1 (d19602 v h) b26 b78 b34 b159 b154 (neg2 b27) (neg2 b35)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  exact u2x2 h.g12.c1079 (neg2 b218) (neg2 b92)

theorem d20064 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 17 ∨ v 3 ∨ v 34 ∨ ¬ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : v 60 := u5x4 (d13485 v h) (neg2 b444) b411 (neg2 b137) (neg2 b172)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b323 : v 323 := u12x0 (d20061 v h) (neg2 b26) (neg2 b68) b63 b21 (neg2 b58) b59 b17 b34 (neg2 b61) b19 b5
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d20065 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b29 : ¬ v 29 := u9x0 (d20056 v h) (neg2 b68) b21 (neg2 b58) b3 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : v 173 := u12x0 (d20064 v h) (neg2 b68) b21 (neg2 b58) b17 b3 b34 (neg2 b444) b19 b5 (neg2 b6) b10
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : ¬ v 102 := u15x1 (d20063 v h) (neg2 b93) b29 (neg2 b68) b21 (neg2 b58) b17 b508 b3 b34 (neg2 b444) b19 b5 (neg2 b6) (neg2 b9)
  exact u2x2 (d18795 v h) b243 b102

theorem d20066 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ ¬ v 444 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d20067 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b21 : v 21 := u8x1 (d20065 v h) (neg2 b68) (neg2 b58) b3 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u9x9 (d17612 v h) (neg2 b9) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d20068 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : ¬ v 58 := u6x0 (d20067 v h) b3 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 h.g7.c614 (neg2 b68) b58

theorem d20069 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 7 ∨ v 17 ∨ v 63 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 61 ∨ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b347 : ¬ v 347 := u7x0 (d16496 v h) (neg2 b275) b19 (neg2 b61) b21 b17 (neg2 b68)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d20070 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 93 ∨ v 138 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 19 ∨ v 70 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : ¬ v 69 := u3x0 (d10443 v h) b137 b138
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b323 : v 323 := u11x0 (d20069 v h) b7 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b61) b19 (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d20071 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 85 ∨ v 60 ∨ v 17 ∨ v 63 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 61 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b7 : v 7 := u11x1 (d20069 v h) b323 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b61) b19 (neg2 b18)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b4 : v 4 := u10x1 (d18599 v h) b60 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : ¬ v 42 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b43)
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d20072 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 60 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b137 : v 137 := u11x0 (d20070 v h) (neg2 b93) b138 b21 (neg2 b68) (neg2 b58) (neg2 b444) b19 b70 (neg2 b18) b10
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b323 : v 323 := u16x0 (d20071 v h) (neg2 b85) b60 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b3) (neg2 b20) (neg2 b61) b19 b5 (neg2 b18) (neg2 b6) b10
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u9x0 (d19581 v h) (neg2 b85) b60 (neg2 b379) b8 b544 b508 b10 b507
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d20073 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b93 : ¬ v 93 := u12x0 (d20072 v h) b60 b21 (neg2 b68) (neg2 b58) (neg2 b3) (neg2 b444) b19 b5 (neg2 b18) (neg2 b6) b10
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b323 : v 323 := u11x0 (d20069 v h) b7 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b61) b19 (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b299 : ¬ v 299 := u6x1 (d10150 v h) b21 (neg2 b86) b548 b547 b550
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d20074 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b60 : v 60 := u11x0 (d20073 v h) b21 (neg2 b68) (neg2 b58) (neg2 b3) (neg2 b444) b19 b5 (neg2 b18) (neg2 b6) b10
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b323 : v 323 := u12x0 (d20061 v h) (neg2 b26) (neg2 b68) b63 b21 (neg2 b58) b59 b17 b34 (neg2 b61) b19 b5
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d20075 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 586 ∨ v 614 ∨ v 33 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b275 : v 275 := u6x0 (d18359 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b18)
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d20076 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 2 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 59 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b63 : ¬ v 63 := u8x0 (d20075 v h) b586 b614 b33 (neg2 b21) (neg2 b68) (neg2 b20) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b60 : v 60 := u7x3 (d15182 v h) b2 b508 (neg2 b379) b10 b33 b373
  exact u8x8 (d16438 v h) b275 (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)

theorem d20077 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 58 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b3 : v 3 := u5x0 (d20068 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u10x0 (d20074 v h) (neg2 b68) (neg2 b58) (neg2 b3) (neg2 b444) b19 b5 (neg2 b18) (neg2 b6) b10
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b33 : v 33 := u10x0 (d20076 v h) b2 (neg2 b21) (neg2 b68) (neg2 b58) b59 b373 (neg2 b20) (neg2 b18) b10
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u9x9 (d17612 v h) (neg2 b9) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d20078 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 7 ∨ v 21 ∨ ¬ v 93 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d20079 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b68 : ¬ v 68 := u6x0 (d20077 v h) (neg2 b58) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b323 : v 323 := u8x0 (d20078 v h) b7 b21 (neg2 b93) b17 (neg2 b58) (neg2 b444) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d20080 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 29 ∨ ¬ v 13 ∨ v 192 ∨ v 172 ∨ ¬ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d20081 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 13 ∨ ¬ v 2 ∨ v 154 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 379 ∨ v 303 ∨ v 351 ∨ v 123 ∨ v 192 ∨ v 172 ∨ v 60 ∨ v 58 ∨ ¬ v 3 ∨ v 34 ∨ ¬ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b37 : ¬ v 37 := u7x0 (d20080 v h) (neg2 b29) (neg2 b13) b192 b172 (neg2 b444) (neg2 b9)
  have b78 : ¬ v 78 := u10x0 (d15002 v h) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d20082 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 21 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : ¬ v 58 := u5x0 (d20079 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b8 : v 8 := u8x3 (d18522 v h) (neg2 b69) b138 b60 (neg2 b444) b4 (neg2 b18) (neg2 b9)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20083 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 101 ∨ v 138 ∨ v 217 ∨ ¬ v 69 ∨ ¬ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b4 : v 4 := u8x5 (d18522 v h) (neg2 b69) b138 b60 b8 (neg2 b444) (neg2 b18) (neg2 b9)
  exact u7x7 (d19791 v h) (neg2 b4) (neg2 b2) b217 b212 b8 b101 b7

theorem d20084 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b58 : ¬ v 58 := u5x0 (d20079 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b3 : v 3 := u5x0 (d20068 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b29 : ¬ v 29 := u20x0 (d20081 v h) (neg2 b85) (neg2 b13) (neg2 b2) b154 (neg2 b102) b508 (neg2 b379) b303 b351 b123 b192 b172 b60 b58 (neg2 b3) b34 (neg2 b444) (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b253 : ¬ v 253 := u6x0 (d20082 v h) b21 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b81 : v 81 := u8x0 (d19632 v h) b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b8 : v 8 := u8x0 (d20083 v h) b101 b138 b217 (neg2 b69) (neg2 b444) (neg2 b18) (neg2 b9)
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20085 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : v 444 := u6x1 (d20039 v h) b443 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b3 : v 3 := u5x0 (d20068 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u5x0 (d20079 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b21 : v 21 := u5x0 (d20084 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x0 (d19060 v h) (neg2 b63) (neg2 b444) (neg2 b18)
  have b208 : v 208 := u8x4 (d20038 v h) (neg2 b21) b25 (neg2 b29) b118 (neg2 b69) b58 (neg2 b20)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d20086 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 24 ∨ v 15 ∨ v 2 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42) (neg2 b48)

theorem d20087 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 138 ∨ v 2 ∨ v 258 ∨ v 60 ∨ ¬ v 508 ∨ v 59 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b15 : ¬ v 15 := u6x4 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b5)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b323 : v 323 := u7x0 (d20086 v h) (neg2 b24) b15 b2 b59 (neg2 b58) (neg2 b18)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20088 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 88 ∨ v 333 ∨ v 285 ∨ v 331 ∨ v 283 ∨ ¬ v 102 ∨ v 60 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u10x10 (d19505 v h) b283 b331 b285 b286 b334 b34 b411 b333 (neg2 b88) b60

theorem d20089 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 138 ∨ ¬ v 102 ∨ v 60 ∨ v 572 ∨ v 612 ∨ v 3 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b23 : v 23 := u6x1 (d14344 v h) (neg2 b275) b572 (neg2 b138) b3 b60
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d20090 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 2 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b88 : v 88 := u13x0 (d20087 v h) (neg2 b138) b2 b258 b60 (neg2 b508) b59 b3 b21 (neg2 b58) (neg2 b5) (neg2 b18) (neg2 b9)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b275 : ¬ v 275 := u10x0 (d20089 v h) b33 (neg2 b34) (neg2 b138) (neg2 b102) b60 b572 b612 b3 (neg2 b18)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b325 : v 325 := u6x0 (d18813 v h) (neg2 b323) b327 b33 b328 (neg2 b88)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  exact u3x3 h.g7.c621 (neg2 b68) (neg2 b83) b49

theorem d20091 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g38.c3418 (neg2 b610) (neg2 b359) b31

theorem d20092 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 60 ∨ v 544 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b85 : v 85 := u2x1 h.g9.c785 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u6x6 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58) b60

theorem d20093 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 92 ∨ v 4 ∨ v 60 ∨ v 572 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : ¬ v 329 := u3x1 h.g34.c3034 (neg2 b574) b4
  exact u2x2 h.g25.c2205 (neg2 b418) b329

theorem d20094 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 4 ∨ v 60 ∨ v 572 ∨ v 3 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b275 : ¬ v 275 := u6x0 (d20093 v h) (neg2 b92) b4 b60 b572 b3
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20095 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 60 ∨ v 20 ∨ v 69 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b142 : ¬ v 142 := u7x0 (d20092 v h) b60 b544 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : v 2 := u5x0 (d18214 v h) b142 b143 b144 b69
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b16 : ¬ v 16 := u13x2 (d18527 v h) b26 b4 b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  exact u4x4 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b46) (neg2 b47)

theorem d20096 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 2 ∨ v 11 ∨ ¬ v 172 ∨ v 138 ∨ v 60 ∨ v 548 ∨ v 59 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b305 : ¬ v 305 := u2x1 h.g24.c2121 (neg2 b401)
  have b445 : ¬ v 445 := u7x4 (d16146 v h) b2 (neg2 b172) b138 (neg2 b374) (neg2 b58) b60
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b22 : ¬ v 22 := u4x1 h.g4.c375 (neg2 b18) (neg2 b42) (neg2 b46)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d20097 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 11 ∨ ¬ v 85 ∨ ¬ v 172 ∨ v 138 ∨ v 60 ∨ v 548 ∨ v 544 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b323 : v 323 := u11x0 (d20096 v h) b2 b11 (neg2 b172) b138 b60 b548 b59 (neg2 b58) b444 (neg2 b18)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b4 : v 4 := u7x1 (d18341 v h) (neg2 b323) b544 b60 (neg2 b85) b3 b543
  have b275 : ¬ v 275 := u5x1 (d10476 v h) b3 b546 b544 (neg2 b85)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  exact u4x4 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b50) (neg2 b54)

theorem d20098 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 20 ∨ v 69 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u13x0 (d20095 v h) b60 b20 b69 (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b2 : v 2 := u13x0 (d20097 v h) b11 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b305 : ¬ v 305 := u2x1 h.g24.c2121 (neg2 b401)
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2205 (neg2 b418) b329

theorem d20099 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 15 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 2 ∨ ¬ v 26 ∨ v 20 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b24 : ¬ v 24 := u7x1 (d20086 v h) b323 b15 b2 b59 (neg2 b58) (neg2 b18)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g5.c461 (neg2 b26) (neg2 b32) (neg2 b42) (neg2 b48)

theorem d20100 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 26 ∨ v 20 ∨ v 69 ∨ v 576 ∨ v 544 ∨ v 572 ∨ ¬ v 29 ∨ v 608 ∨ v 81 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b85 : v 85 := u2x1 h.g9.c785 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b15 : ¬ v 15 := u6x4 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b5)
  have b323 : v 323 := u10x0 (d20099 v h) b15 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u6x6 (d10192 v h) b12 (neg2 b305) b574 b572 b571 (neg2 b92)

theorem d20101 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 2 ∨ v 25 ∨ ¬ v 26 ∨ v 20 ∨ v 544 ∨ v 608 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b15 : v 15 := u10x1 (d20099 v h) b323 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  exact u3x3 h.g31.c2742 (neg2 b546) (neg2 b365) b16

theorem d20103 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 2 ∨ ¬ v 34 ∨ v 20 ∨ ¬ v 63 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b44 : ¬ v 44 := u3x1 (d18682 v h) (neg2 b42) (neg2 b34)
  have b430 : v 430 := u5x3 (d9913 v h) (neg2 b63) (neg2 b379) b10 b429
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  exact u2x2 h.g27.c2355 (neg2 b458) b52

theorem d20104 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : v 60 := u12x0 (d20098 v h) b20 b69 (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b138 : ¬ v 138 := u17x0 (d20100 v h) (neg2 b26) b20 b69 b576 b544 b572 (neg2 b29) b608 b81 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b54 : ¬ v 54 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b50)
  exact u2x2 h.g24.c2125 (neg2 b402) b54

theorem d20105 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 2 ∨ v 60 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : ¬ v 93 := u13x2 (d20090 v h) (neg2 b138) b2 b60 (neg2 b17) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d20106 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u11x0 (d20104 v h) (neg2 b17) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b85 : v 85 := u9x0 (d18602 v h) (neg2 b68) b33 b572 b60 b612 b3 b34 (neg2 b20)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b142 : ¬ v 142 := u7x0 (d20092 v h) b60 b544 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u12x0 (d20105 v h) b2 b60 (neg2 b17) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u13x3 (d20097 v h) b2 b11 (neg2 b85) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  exact u5x5 (d18938 v h) b2 b143 (neg2 b58) b144 b142

theorem d20107 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u11x0 (d20104 v h) (neg2 b17) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b85 : v 85 := u9x0 (d18602 v h) (neg2 b68) b33 b572 b60 b612 b3 b34 (neg2 b20)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b2 : v 2 := u11x0 (d20106 v h) (neg2 b17) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b305 : ¬ v 305 := u2x1 h.g24.c2121 (neg2 b401)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g3.c272 (neg2 b12) (neg2 b44) (neg2 b46)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  exact u7x7 (d18327 v h) b329 (neg2 b17) b60 b8 b3 (neg2 b20) (neg2 b378)

theorem d20108 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 60 ∨ v 17 ∨ v 576 ∨ v 572 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  exact u6x6 (d18236 v h) b17 b19 (neg2 b93) b576 (neg2 b58) b444

theorem d20109 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 2 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u10x0 (d20107 v h) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u10x0 (d20108 v h) b60 b17 b576 b572 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b20 : v 20 := u12x1 (d20098 v h) b60 b69 (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : v 19 := u10x3 (d18384 v h) b17 b21 (neg2 b63) (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  exact u7x7 (d18341 v h) (neg2 b323) b4 b544 b60 (neg2 b85) b3 b543

theorem d20110 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u10x0 (d20107 v h) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b60 : v 60 := u11x0 (d20109 v h) b2 (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b138 : ¬ v 138 := u17x0 (d20100 v h) (neg2 b26) b20 b69 b576 b544 b572 (neg2 b29) b608 b81 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d20111 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b17 : ¬ v 17 := u10x0 (d20107 v h) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u10x0 (d20110 v h) (neg2 b508) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b20 : ¬ v 20 := u10x4 (d18384 v h) b17 b21 (neg2 b63) b19 (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b86 : ¬ v 86 := u7x2 (d18278 v h) b17 b19 b20 (neg2 b58) b443 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d20112 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 27 ∨ ¬ v 101 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ ¬ v 92 ∨ ¬ v 33 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b88 : ¬ v 88 := u9x1 (d20088 v h) b34 b333 b285 b331 b283 (neg2 b102) b60 b411
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b572 : v 572 := u6x3 (d20094 v h) (neg2 b92) b4 b60 b3 (neg2 b58)
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g34.c3023 (neg2 b572) b16
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d20113 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 17 ∨ ¬ v 138 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b572 : v 572 := u10x4 (d20108 v h) (neg2 b138) b60 b17 b576 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b26 : ¬ v 26 := u11x0 (d18227 v h) b17 b508 (neg2 b31) (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b69 : ¬ v 69 := u6x5 (d18182 v h) b2 b26 (neg2 b6) (neg2 b58) (neg2 b101)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b544 : v 544 := u7x2 (d20092 v h) (neg2 b142) b60 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  exact u3x3 h.g34.c3022 (neg2 b572) (neg2 b64) b12

theorem d20114 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b17 : ¬ v 17 := u20x0 (d20112 v h) b27 (neg2 b101) (neg2 b102) (neg2 b93) b333 b285 b291 b339 (neg2 b92) (neg2 b33) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b576 : v 576 := u12x0 (d20113 v h) b17 (neg2 b138) b60 b2 b508 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b544 : v 544 := u7x2 (d20092 v h) (neg2 b142) b60 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  exact u2x2 (d18709 v h) b30 (neg2 b64)

theorem d20116 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 4 ∨ ¬ v 29 ∨ v 60 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b572 : v 572 := u6x3 (d20094 v h) (neg2 b92) b4 b60 b3 (neg2 b58)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  exact u2x2 h.g34.c3015 (neg2 b572) b65

theorem d20117 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 20 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u7x0 (d20116 v h) b4 (neg2 b29) b60 b3 (neg2 b58) (neg2 b9)
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b544 : v 544 := u7x2 (d20092 v h) (neg2 b142) b60 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  exact u2x2 (d18709 v h) b30 (neg2 b64)

theorem d20118 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 60 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u11x0 (d20114 v h) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b93 : ¬ v 93 := u12x0 (d20117 v h) b20 b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u10x4 (d19156 v h) b21 (neg2 b86) b20 b547 b575 b508 b444 b507 b443
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b544 : v 544 := u13x7 (d20097 v h) b2 b11 (neg2 b85) (neg2 b172) b138 b60 b548 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b323 : v 323 := u11x0 (d20096 v h) b2 b11 (neg2 b172) b138 b60 b548 b59 (neg2 b58) b444 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b275 : ¬ v 275 := u5x0 (d19910 v h) (neg2 b323) (neg2 b8) b508 b60
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d20119 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 60 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  exact u8x8 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10

theorem d20120 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 576 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 138 ∨ v 60 ∨ v 2 ∨ v 59 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b142 : ¬ v 142 := u7x0 (d20092 v h) b60 b544 b3 (neg2 b58) (neg2 b5) (neg2 b6)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b27 : ¬ v 27 := u4x2 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b31)
  have b29 : ¬ v 29 := u4x2 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b31)
  have b173 : ¬ v 173 := u4x0 (d15156 v h) b27 b21 b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b22 : ¬ v 22 := u5x4 (d11139 v h) (neg2 b208) (neg2 b12) (neg2 b92) (neg2 b93)
  have b548 : v 548 := u13x6 (d20097 v h) b2 b11 (neg2 b85) (neg2 b172) b138 b60 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b64 : ¬ v 64 := u3x1 h.g35.c3063 (neg2 b576) b22
  exact u2x2 h.g32.c2759 (neg2 b548) b64

theorem d20121 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 60 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u11x0 (d20118 v h) b60 b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u11x0 (d20114 v h) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b20 : v 20 := u12x1 (d20117 v h) (neg2 b93) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b544 : v 544 := u15x0 (d20120 v h) (neg2 b576) (neg2 b93) (neg2 b85) b138 b60 b2 b59 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u5x5 (d18849 v h) b78 b157 b158 b34 b159

theorem d20122 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 548 ∨ ¬ v 172 ∨ ¬ v 85 ∨ v 138 ∨ v 60 ∨ v 2 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d20123 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ v 4 ∨ v 548 ∨ ¬ v 172 ∨ v 138 ∨ v 60 ∨ v 2 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b143 : ¬ v 143 := u7x0 (d20116 v h) b4 (neg2 b29) b60 b3 (neg2 b58) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b323 : v 323 := u11x0 (d20096 v h) b2 b11 (neg2 b172) b138 b60 b548 b59 (neg2 b58) b444 (neg2 b18)
  have b144 : v 144 := u5x3 (d18938 v h) b2 b143 (neg2 b58) b142
  have b602 : ¬ v 602 := u3x0 h.g37.c3330 (neg2 b323) b3
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b600 : v 600 := u6x3 (d10251 v h) (neg2 b281) b4 b602 (neg2 b99) b599
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : v 66 := u2x1 h.g37.c3312 (neg2 b600)
  exact u2x2 (d18686 v h) (neg2 b66) b32

theorem d20124 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 172 ∨ v 17 ∨ ¬ v 85 ∨ v 138 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b19 : v 19 := u7x1 (d18278 v h) b17 (neg2 b86) b20 (neg2 b58) b443 b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b544 : v 544 := u14x0 (d20122 v h) b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b29 : ¬ v 29 := u14x0 (d20123 v h) (neg2 b30) b4 b548 (neg2 b172) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  exact u3x3 h.g10.c901 (neg2 b172) (neg2 b87) b27

theorem d20125 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 544 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u7x7 (d20047 v h) b323 b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)

theorem d20126 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 4 ∨ v 11 ∨ ¬ v 12 ∨ v 2 ∨ v 59 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b42) (neg2 b46)

theorem d20127 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 85 ∨ v 60 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b4 : v 4 := u14x0 (d20125 v h) b544 (neg2 b20) (neg2 b85) b60 b2 b508 b59 b3 (neg2 b58) (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b323 : v 323 := u7x0 (d20126 v h) (neg2 b4) b11 (neg2 b12) b2 b59 (neg2 b58)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u3x3 h.g26.c2313 (neg2 b445) (neg2 b305) b22

theorem d20128 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b138 : ¬ v 138 := u11x0 (d20114 v h) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u11x0 (d20118 v h) b60 b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u11x0 (d20121 v h) b60 b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b20 : v 20 := u15x0 (d20124 v h) (neg2 b172) b17 (neg2 b85) b138 b60 b2 b508 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : v 544 := u15x0 (d20127 v h) (neg2 b20) b17 (neg2 b85) b60 b2 b508 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d20129 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 19 ∨ v 20 ∨ v 213 ∨ v 223 ∨ v 218 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d20130 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 87 ∨ ¬ v 19 ∨ ¬ v 101 ∨ v 279 ∨ v 327 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d20131 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 213 ∨ v 27 ∨ v 189 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 279 ∨ v 327 ∨ v 218 ∨ ¬ v 26 ∨ v 508 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b17 : ¬ v 17 := u10x0 (d20130 v h) (neg2 b87) (neg2 b19) (neg2 b101) b279 b327 (neg2 b26) (neg2 b58) (neg2 b5) (neg2 b18)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b31 : ¬ v 31 := u11x3 (d18227 v h) (neg2 b26) b17 b508 (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d20132 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 608 ∨ ¬ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 508 ∨ v 59 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b63 : v 63 := u7x0 (d19288 v h) b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  exact u9x9 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)

theorem d20133 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 548 ∨ ¬ v 65 ∨ v 19 ∨ v 79 ∨ v 17 ∨ v 334 ∨ v 286 ∨ v 194 ∨ v 333 ∨ v 285 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b281 : ¬ v 281 := u6x0 (d18804 v h) b283 b4 (neg2 b85) b286 b285
  have b329 : ¬ v 329 := u6x2 (d18805 v h) (neg2 b85) b331 b4 b334 b333
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b86 : ¬ v 86 := u8x2 (d18397 v h) b548 b7 b17 b19 (neg2 b58) (neg2 b378) b444
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d20134 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 15 ∨ ¬ v 16 ∨ ¬ v 4 ∨ v 2 ∨ v 59 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b42) (neg2 b48)

theorem d20135 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b20 : v 20 := u19x0 (d20131 v h) b213 b27 b189 (neg2 b101) (neg2 b29) (neg2 b93) b279 b327 b218 (neg2 b26) b508 (neg2 b68) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b17 : ¬ v 17 := u14x0 (d20132 v h) b608 (neg2 b20) (neg2 b101) (neg2 b29) (neg2 b93) b508 b59 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b85 : v 85 := u2x1 h.g9.c785 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b4 : v 4 := u17x0 (d20133 v h) (neg2 b85) b548 (neg2 b65) b19 b79 b17 b334 b286 b194 b333 b285 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c208 (neg2 b4) (neg2 b26) (neg2 b31)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b323 : v 323 := u7x0 (d20134 v h) b15 (neg2 b16) (neg2 b4) b2 b59 (neg2 b58)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b311 : ¬ v 311 := u6x1 (d10137 v h) b14 b546 b544 b543 (neg2 b85)
  exact u5x5 (d10191 v h) b311 b574 b572 b571 (neg2 b92)

theorem d20136 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 544 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 25 ∨ v 20 ∨ ¬ v 85 ∨ ¬ v 26 ∨ v 2 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b608 : v 608 := u17x10 (d20101 v h) b323 (neg2 b102) (neg2 b101) (neg2 b93) (neg2 b85) b2 b25 (neg2 b26) b20 b544 b59 b3 (neg2 b58) (neg2 b5) (neg2 b18) (neg2 b6)
  have b15 : v 15 := u10x1 (d20099 v h) b323 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  exact u2x2 (d18686 v h) (neg2 b66) b32

theorem d20137 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 17 ∨ v 20 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b138 : ¬ v 138 := u10x0 (d20135 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u9x0 (d18474 v h) b508 (neg2 b85) (neg2 b17) (neg2 b58) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b323 : v 323 := u17x0 (d20136 v h) b544 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) b25 b20 (neg2 b85) (neg2 b26) b2 b59 b3 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b275 : ¬ v 275 := u5x1 (d10476 v h) b3 b546 b544 (neg2 b85)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d20138 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 544 ∨ v 35 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 85 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b63 : ¬ v 63 := u9x0 (d15310 v h) b413 (neg2 b85) b508 b543 b411 b4 b10 b507
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  exact u5x5 (d9980 v h) b63 (neg2 b377) b35 b522 b521

theorem d20139 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 20 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u10x0 (d20135 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u12x0 (d20137 v h) (neg2 b17) b20 b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u10x4 (d19156 v h) b21 (neg2 b86) b20 b547 b575 b508 b444 b507 b443
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u9x0 (d18474 v h) b508 (neg2 b85) (neg2 b17) (neg2 b58) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b323 : v 323 := u13x0 (d20138 v h) b544 b35 b4 (neg2 b19) (neg2 b85) b2 b508 b59 b3 (neg2 b58) (neg2 b18) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b275 : ¬ v 275 := u5x1 (d10476 v h) b3 b546 b544 (neg2 b85)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b63 : ¬ v 63 := u9x0 (d15310 v h) b413 (neg2 b85) b508 b543 b411 b4 b10 b507
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d20140 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 79 ∨ v 17 ∨ v 20 ∨ ¬ v 26 ∨ v 2 ∨ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b31 : ¬ v 31 := u11x3 (d18227 v h) (neg2 b26) b17 b508 (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b23 : v 23 := u9x0 (d18246 v h) b17 b22 (neg2 b86) (neg2 b93) b20 (neg2 b58) b443 b444
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d20141 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 544 ∨ ¬ v 19 ∨ ¬ v 86 ∨ v 17 ∨ v 548 ∨ ¬ v 85 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b35 : v 35 := u13x2 (d20138 v h) b323 b544 b4 (neg2 b19) (neg2 b85) b2 b508 b59 b3 (neg2 b58) (neg2 b18) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b299 : ¬ v 299 := u6x0 (d19207 v h) (neg2 b85) (neg2 b379) b10 b4 b8
  have b509 : v 509 := u9x2 (d17389 v h) b17 (neg2 b275) (neg2 b86) b443 b548 b507 b444 b508
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20142 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u10x0 (d20135 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b17 : ¬ v 17 := u11x0 (d20139 v h) b20 b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b93 : ¬ v 93 := u13x0 (d20140 v h) b79 b17 b20 (neg2 b26) b2 b508 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u7x1 (d18278 v h) b17 (neg2 b86) b20 (neg2 b58) b443 b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b323 : v 323 := u16x0 (d20141 v h) b544 (neg2 b19) (neg2 b86) b17 b548 (neg2 b85) b2 b508 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b54 : ¬ v 54 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b50)
  exact u2x2 h.g24.c2125 (neg2 b402) b54

theorem d20143 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 576 ∨ v 81 ∨ v 257 ∨ v 612 ∨ ¬ v 20 ∨ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b24 : ¬ v 24 := u9x4 (d18766 v h) b508 b612 b444 (neg2 b102) (neg2 b19) (neg2 b20) (neg2 b377) b443
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d20144 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 257 ∨ v 612 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 508 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b63 : v 63 := u7x0 (d19288 v h) b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u10x0 (d20143 v h) b576 b81 b257 b612 (neg2 b20) b508 b21 (neg2 b58) b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u10x3 (d19782 v h) b576 b548 (neg2 b377) b443 b444 b508 (neg2 b86) b21 b507
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  exact u9x9 (d19061 v h) (neg2 b63) b4 b411 b507 b543 b10 (neg2 b85) b508 b8

theorem d20145 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 13 ∨ ¬ v 65 ∨ ¬ v 26 ∨ v 2 ∨ v 59 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b405 : v 405 := u5x3 (d9725 v h) (neg2 b65) (neg2 b381) b406 b13
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  exact u4x4 h.g5.c460 (neg2 b26) (neg2 b31) (neg2 b42) (neg2 b47)

theorem d20146 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 144 ∨ ¬ v 65 ∨ ¬ v 102 ∨ v 63 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 60 ∨ v 2 ∨ v 508 ∨ v 59 ∨ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b323 : v 323 := u7x0 (d20145 v h) b13 (neg2 b65) (neg2 b26) b2 b59 (neg2 b58)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b610 : v 610 := u6x2 (d10267 v h) b30 (neg2 b305) b608 (neg2 b101) b607
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b614 : v 614 := u10x0 (d19925 v h) (neg2 b445) (neg2 b20) b537 b517 (neg2 b60) b63 (neg2 b102) (neg2 b58) (neg2 b18)
  have b25 : v 25 := u3x2 h.g38.c3412 (neg2 b610) (neg2 b323)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  exact u4x4 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d20147 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u10x0 (d20135 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b20 : v 20 := u10x0 (d20142 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b17 : ¬ v 17 := u13x0 (d20144 v h) b257 b612 (neg2 b20) (neg2 b85) b508 (neg2 b68) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) b10
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b63 : ¬ v 63 := u10x2 (d18384 v h) b17 b21 b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b208 : v 208 := u17x0 (d20146 v h) b144 (neg2 b65) (neg2 b102) b63 b17 (neg2 b20) (neg2 b85) (neg2 b60) b2 b508 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b9)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b7 : v 7 := u8x1 (d18397 v h) b548 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b413 : v 413 := u4x1 (d18830 v h) b414 b411 b8
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20148 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 544 ∨ v 22 ∨ v 17 ∨ ¬ v 85 ∨ v 3 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d20149 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 22 ∨ v 17 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b275 : ¬ v 275 := u8x0 (d20148 v h) b544 b22 b17 (neg2 b85) b3 b443 b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u3x3 h.g26.c2313 (neg2 b445) (neg2 b305) b22

theorem d20150 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  exact u4x4 h.g2.c177 (neg2 b4) (neg2 b8) (neg2 b18) (neg2 b20)

theorem d20151 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : v 60 := u10x0 (d20128 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b138 : ¬ v 138 := u10x0 (d20135 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b20 : v 20 := u10x0 (d20142 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b17 : ¬ v 17 := u13x0 (d20144 v h) b257 b612 (neg2 b20) (neg2 b85) b508 (neg2 b68) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) b10
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b93 : ¬ v 93 := u10x0 (d20147 v h) b2 (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b544 : ¬ v 544 := u4x0 (d20150 v h) (neg2 b20) (neg2 b60) (neg2 b18)
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b7 : v 7 := u8x1 (d18397 v h) b548 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u2x1 h.g24.c2124 (neg2 b402)
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d20152 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 19 ∨ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b86 : ¬ v 86 := u10x1 (d19156 v h) b21 b20 b547 b19 b575 b508 b444 b507 b443
  have b93 : ¬ v 93 := u9x8 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u2x2 (d18831 v h) b172 b173

theorem d20154 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 63 ∨ v 34 ∨ ¬ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d20155 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 2 ∨ v 508 ∨ v 136 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b63 : ¬ v 63 := u10x2 (d18384 v h) b17 b21 b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b35 : v 35 := u8x0 (d20154 v h) b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b85 : ¬ v 85 := u8x1 (d19760 v h) b4 b508 b507 b60 (neg2 b379) b8 b10
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  exact u3x3 (d18962 v h) b137 b138 b136

theorem d20156 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u9x0 (d20111 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u9x0 (d20151 v h) (neg2 b68) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b60 : v 60 := u12x0 (d20155 v h) (neg2 b2) b508 b136 b3 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b173 : ¬ v 173 := u4x0 (d15156 v h) b27 b21 b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b35 : v 35 := u8x0 (d20154 v h) b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u7x7 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b7 b212

theorem d20157 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9089 v h) b3
  have b68 : ¬ v 68 := u8x0 (d20156 v h) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b508 : v 508 := u11x3 (d20114 v h) (neg2 b138) b60 b2 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  exact u10x10 (d20091 v h) (neg2 b13) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)

theorem d20158 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9089 v h) b3
  have b68 : ¬ v 68 := u8x0 (d20156 v h) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u8x0 (d20157 v h) b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b508 : v 508 := u12x2 (d20155 v h) b60 (neg2 b2) b136 b3 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  exact u3x3 h.g35.c3062 (neg2 b576) (neg2 b63) b21

theorem d20159 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 173 ∨ v 556 ∨ v 252 ∨ v 217 ∨ ¬ v 102 ∨ v 258 ∨ ¬ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b222 : v 222 := u10x3 (d18289 v h) b94 (neg2 b3) (neg2 b17) b253 b252 b217 b20 (neg2 b68) b10
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  exact u5x5 (d10159 v h) b305 b558 b556 b555 (neg2 b88)

theorem d20160 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 137 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 102 ∨ v 258 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  exact u8x8 (d18329 v h) b16 b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)

theorem d20161 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 13 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 17 ∨ v 20 ∨ v 59 ∨ v 576 ∨ v 612 ∨ ¬ v 63 ∨ v 2 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b55 : v 55 := u2x1 h.g24.c2136 (neg2 b406)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b39 : ¬ v 39 := u4x1 h.g6.c544 (neg2 b34) (neg2 b50) (neg2 b55)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u8x8 (d18266 v h) (neg2 b311) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59

theorem d20162 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 34 ∨ v 556 ∨ ¬ v 85 ∨ ¬ v 102 ∨ v 258 ∨ ¬ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b138 : ¬ v 138 := u19x0 (d20159 v h) (neg2 b173) b556 b252 b217 (neg2 b102) b258 (neg2 b17) b20 b60 (neg2 b68) (neg2 b508) b2 (neg2 b3) b21 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u14x1 (d20160 v h) b34 (neg2 b173) (neg2 b85) (neg2 b102) b258 b4 (neg2 b17) (neg2 b508) (neg2 b3) b21 (neg2 b58) (neg2 b6) b10
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d20163 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b85 : v 85 := u2x1 h.g9.c785 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b34 : ¬ v 34 := u14x0 (d20161 v h) b13 (neg2 b102) (neg2 b93) (neg2 b17) b20 b59 b576 b612 (neg2 b63) b2 (neg2 b58) (neg2 b18) (neg2 b9)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b173 : ¬ v 173 := u18x0 (d20162 v h) b34 b556 (neg2 b85) (neg2 b102) b258 (neg2 b17) b20 b60 (neg2 b68) (neg2 b508) b2 (neg2 b3) b21 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  exact u6x6 (d18804 v h) (neg2 b281) b283 b4 (neg2 b85) b286 b285

theorem d20164 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 285 ∨ v 34 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 4 ∨ v 19 ∨ ¬ v 17 ∨ v 60 ∨ v 548 ∨ v 544 ∨ v 612 ∨ v 283 ∨ ¬ v 3 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : ¬ v 281 := u6x0 (d18804 v h) b283 b4 (neg2 b85) b286 b285
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20165 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 252 ∨ v 257 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 3 ∨ v 21 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d20166 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 4 ∨ v 19 ∨ ¬ v 17 ∨ v 60 ∨ v 548 ∨ v 544 ∨ v 612 ∨ v 283 ∨ ¬ v 3 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  exact u15x15 (d20164 v h) (neg2 b102) b285 b34 (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)

theorem d20167 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : ¬ v 93 := u13x0 (d20163 v h) (neg2 b17) b20 b60 (neg2 b68) (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b90 : v 90 := u5x0 (d18816 v h) (neg2 b323) b325 b328 b327
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b35 : ¬ v 35 := u4x1 h.g6.c540 (neg2 b34) (neg2 b50) (neg2 b51)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2361 (neg2 b461) b287

theorem d20168 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 576 ∨ ¬ v 29 ∨ v 608 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d20169 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u12x1 (d20167 v h) (neg2 b17) b60 (neg2 b68) (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b588 : ¬ v 588 := u2x0 (d18701 v h) b44
  have b616 : ¬ v 616 := u2x0 (d18702 v h) b44
  have b560 : ¬ v 560 := u2x0 (d18703 v h) b44
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  exact u7x7 (d19467 v h) (neg2 b323) b41 b560 (neg2 b275) b277 b616 b588

theorem d20170 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ v 17 ∨ v 576 ∨ ¬ v 29 ∨ v 608 ∨ v 81 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20171 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 102 ∨ ¬ v 19 ∨ ¬ v 86 ∨ v 17 ∨ v 59 ∨ ¬ v 85 ∨ v 548 ∨ v 612 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b142 : v 142 := u8x1 (d18013 v h) b15 b16 b612 (neg2 b102) (neg2 b85) b2 (neg2 b58)
  have b323 : v 323 := u7x0 (d20086 v h) (neg2 b24) b15 b2 b59 (neg2 b58) (neg2 b18)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d20172 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 79 ∨ v 17 ∨ v 59 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u13x0 (d20170 v h) b20 b17 b576 (neg2 b29) b608 b81 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b19 : v 19 := u7x1 (d18278 v h) b17 (neg2 b86) b20 (neg2 b58) b443 b444
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b24 : ¬ v 24 := u15x0 (d20171 v h) (neg2 b102) (neg2 b19) (neg2 b86) b17 b59 (neg2 b85) b548 b612 b2 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b93 : ¬ v 93 := u2x1 h.g12.c1093 (neg2 b223)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b99 : ¬ v 99 := u2x1 h.g14.c1220 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b38 : ¬ v 38 := u3x2 (d18717 v h) (neg2 b7) (neg2 b11)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d20173 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b20 : v 20 := u12x0 (d20172 v h) b79 b17 b59 (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : v 19 := u10x3 (d18384 v h) b17 b21 (neg2 b63) (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d20174 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b17 : v 17 := u10x0 (d20173 v h) (neg2 b68) (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : v 60 := u11x1 (d20169 v h) (neg2 b17) (neg2 b68) (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b275 : ¬ v 275 := u7x1 (d19578 v h) b610 b207 b580 b582 b25 b608
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b52 : ¬ v 52 := u3x1 (d18673 v h) (neg2 b50) (neg2 b34)
  have b429 : v 429 := u5x4 (d9913 v h) (neg2 b63) (neg2 b379) b10 b430
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  exact u2x2 h.g27.c2352 (neg2 b457) b44

theorem d20175 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b85 : v 85 := u9x0 (d20168 v h) b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b68 : ¬ v 68 := u9x0 (d20174 v h) (neg2 b508) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b20 : v 20 := u13x1 (d20170 v h) (neg2 b173) b17 b576 (neg2 b29) b608 b81 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b15 : ¬ v 15 := u6x4 (d19245 v h) b252 (neg2 b138) (neg2 b9) b81 (neg2 b5)
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u4x4 (d18868 v h) b213 b7 b214 b212

theorem d20176 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b63 : v 63 := u7x0 (d19288 v h) b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)
  have b85 : ¬ v 85 := u9x6 (d19061 v h) (neg2 b63) b4 b411 b507 b543 b10 b508 b8
  have b60 : v 60 := u7x3 (d15182 v h) b2 b508 (neg2 b379) b10 b33 b373
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b608 : v 608 := u9x3 (d20168 v h) b85 b576 (neg2 b29) b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  exact u2x2 (d18661 v h) (neg2 b608) b28

theorem d20177 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 60 ∨ v 79 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b85 : ¬ v 85 := u10x3 (d18599 v h) b60 b4 (neg2 b3) b2 b508 b507 (neg2 b379) b373 b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b99 : ¬ v 99 := u4x1 (d19000 v h) (neg2 b92) b8 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b26 : ¬ v 26 := u13x4 (d20140 v h) (neg2 b93) b79 b17 b20 b2 b508 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b87 : v 87 := u8x0 (d20129 v h) (neg2 b19) b20 b213 b223 b218 (neg2 b5) (neg2 b6)
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d20178 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 20 ∨ v 8 ∨ v 79 ∨ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b99 : ¬ v 99 := u4x1 (d19000 v h) (neg2 b92) b8 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b87 : ¬ v 87 := u2x1 h.g11.c952 (neg2 b187)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b7 : v 7 := u6x5 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b87
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d20179 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 19 ∨ ¬ v 4 ∨ v 217 ∨ v 35 ∨ ¬ v 33 ∨ v 17 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d20180 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ v 144 ∨ ¬ v 86 ∨ v 34 ∨ v 60 ∨ v 508 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d20181 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 19 ∨ ¬ v 4 ∨ v 217 ∨ v 34 ∨ v 60 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b173 : ¬ v 173 := u14x0 (d20179 v h) b19 (neg2 b4) b217 b35 (neg2 b33) b17 b508 (neg2 b3) (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b29 : ¬ v 29 := u13x0 (d20180 v h) (neg2 b31) b144 (neg2 b86) b34 b60 b508 b2 b21 (neg2 b58) (neg2 b5) (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d20182 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 142 ∨ ¬ v 29 ∨ ¬ v 548 ∨ v 193 ∨ ¬ v 4 ∨ v 217 ∨ v 34 ∨ v 35 ∨ v 8 ∨ v 60 ∨ v 79 ∨ v 508 ∨ v 2 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u3x2 h.g32.c2767 (neg2 b548) (neg2 b66)
  exact u4x4 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d20183 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 548 ∨ v 193 ∨ ¬ v 4 ∨ v 217 ∨ v 34 ∨ v 35 ∨ v 60 ∨ v 79 ∨ v 508 ∨ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b243 : v 243 := u17x0 (d20182 v h) b142 (neg2 b29) (neg2 b548) b193 (neg2 b4) b217 b34 b35 b8 b60 b79 b508 b2 (neg2 b58) (neg2 b18) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b144 : v 144 := u5x3 (d18938 v h) b2 b143 (neg2 b58) b142
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b65 : ¬ v 65 := u3x1 h.g32.c2766 (neg2 b548) b23
  have b584 : v 584 := u8x1 (d18419 v h) b39 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  exact u2x2 h.g36.c3138 (neg2 b584) b65

theorem d20184 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 193 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 217 ∨ v 34 ∨ v 60 ∨ v 79 ∨ v 508 ∨ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b29 : ¬ v 29 := u16x0 (d20183 v h) (neg2 b548) b193 (neg2 b4) b217 b34 b35 b60 b79 b508 b2 (neg2 b3) (neg2 b58) b444 (neg2 b18) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b28 : ¬ v 28 := u3x0 (d18647 v h) (neg2 b30) (neg2 b38)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20185 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 68 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b20 : v 20 := u10x0 (d20177 v h) b60 b79 b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b85 : v 85 := u12x0 (d20178 v h) (neg2 b20) b8 b79 b508 b2 b21 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : v 4 := u10x1 (d18599 v h) b60 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b173 : ¬ v 173 := u14x0 (d20179 v h) b19 (neg2 b4) b217 b35 (neg2 b33) b17 b508 (neg2 b3) (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u13x0 (d20181 v h) b19 (neg2 b4) b217 b34 b60 b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b548 : ¬ v 548 := u16x0 (d20184 v h) b193 (neg2 b86) (neg2 b4) b217 b34 b60 b79 b508 b2 (neg2 b3) (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b323 : v 323 := u7x0 (d20126 v h) (neg2 b4) b11 (neg2 b12) b2 b59 (neg2 b58)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  exact u3x3 h.g32.c2777 (neg2 b550) (neg2 b323) b17

theorem d20186 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 612 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 68 ∨ v 17 ∨ v 508 ∨ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b24 : ¬ v 24 := u15x0 (d20171 v h) (neg2 b102) (neg2 b19) (neg2 b86) b17 b59 (neg2 b85) b548 b612 b2 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b16 : ¬ v 16 := u3x0 (d18728 v h) (neg2 b8) (neg2 b40)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d20187 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 85 ∨ v 544 ∨ v 4 ∨ v 508 ∨ ¬ v 58 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b299 : ¬ v 299 := u6x0 (d19207 v h) (neg2 b85) (neg2 b379) b10 b4 b8
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b413 : v 413 := u4x1 (d18830 v h) b414 b411 b8
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20188 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 68 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u9x0 (d20185 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b93 : ¬ v 93 := u13x0 (d20140 v h) b79 b17 b20 (neg2 b26) b2 b508 b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b612 : v 612 := u17x1 (d20186 v h) (neg2 b8) (neg2 b85) (neg2 b86) b20 (neg2 b68) b17 b508 b2 (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b30 : ¬ v 30 := u4x1 h.g5.c431 (neg2 b26) (neg2 b34) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b94 : ¬ v 94 := u11x4 (d18136 v h) b22 b30 b548 b580 b27 (neg2 b86) b444 b579 b547 b443
  exact u2x2 h.g12.c1092 (neg2 b223) b94

theorem d20189 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 20 ∨ v 59 ∨ v 17 ∨ v 508 ∨ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20190 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 25 ∨ v 27 ∨ ¬ v 4 ∨ v 217 ∨ v 8 ∨ v 608 ∨ v 59 ∨ v 17 ∨ v 2 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b323 : v 323 := u7x0 (d20134 v h) b15 (neg2 b16) (neg2 b4) b2 b59 (neg2 b58)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d20192 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 68 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b60 : v 60 := u9x0 (d20185 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b20 : v 20 := u9x0 (d20188 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u13x0 (d20189 v h) (neg2 b20) b59 b17 b508 b2 (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b85 : v 85 := u12x0 (d20178 v h) (neg2 b20) b8 b79 b508 b2 b21 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u4x0 (d20150 v h) (neg2 b20) (neg2 b60) (neg2 b18)
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b27 : ¬ v 27 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b26)
  have b173 : ¬ v 173 := u14x0 (d20190 v h) b25 b27 (neg2 b4) b217 b8 b608 b59 b17 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b63 : ¬ v 63 := u10x2 (d18384 v h) b17 b21 b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b102 : v 102 := u11x4 (d18634 v h) b81 b8 b63 b21 b257 (neg2 b85) (neg2 b58) (neg2 b20) (neg2 b18) b10
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b7 : v 7 := u6x5 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b87
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b323 : v 323 := u7x0 (d20134 v h) b15 (neg2 b16) (neg2 b4) b2 b59 (neg2 b58)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b414 : v 414 := u4x0 (d18830 v h) b413 b411 b8
  exact u4x4 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414) (neg2 b445)

theorem d20193 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 217 ∨ v 8 ∨ v 580 ∨ v 612 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b24 : ¬ v 24 := u3x0 (d18666 v h) (neg2 b40) (neg2 b20)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b81 : ¬ v 81 := u9x7 (d19682 v h) b23 b364 b39 b316 b580 (neg2 b94) (neg2 b86) b579
  exact u5x5 (d18780 v h) b257 b81 b21 b258 b259

theorem d20194 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b60 : v 60 := u9x0 (d20185 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b20 : v 20 := u9x0 (d20188 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b544 : ¬ v 544 := u4x0 (d20150 v h) (neg2 b20) (neg2 b60) (neg2 b18)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b63 : ¬ v 63 := u10x2 (d18384 v h) b17 b21 b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b8 : ¬ v 8 := u13x0 (d20189 v h) (neg2 b20) b59 b17 b508 b2 (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b85 : v 85 := u12x0 (d20178 v h) (neg2 b20) b8 b79 b508 b2 b21 (neg2 b58) b444 (neg2 b5) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b27 : ¬ v 27 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b26)
  have b173 : ¬ v 173 := u14x0 (d20190 v h) b25 b27 (neg2 b4) b217 b8 b608 b59 b17 b2 (neg2 b58) b444 (neg2 b5) (neg2 b6)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b33 : v 33 := u9x0 (d20192 v h) (neg2 b68) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b102 : ¬ v 102 := u16x0 (d20193 v h) b35 (neg2 b33) (neg2 b86) (neg2 b4) b217 b8 b580 b612 (neg2 b20) b508 (neg2 b3) b21 (neg2 b58) b444 (neg2 b18)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b81 : v 81 := u11x0 (d18634 v h) b8 b63 b21 b102 b257 (neg2 b85) (neg2 b58) (neg2 b20) (neg2 b18) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u9x1 (d19105 v h) (neg2 b86) b27 (neg2 b94) b337 b443 b444 b289 b19
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d20195 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b539 : ¬ v 539 := u2x0 h.g30.c2663 (neg2 b58)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b508 : ¬ v 508 := u8x0 (d20175 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u8x0 (d20176 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u8x0 (d20194 v h) b2 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b59 : v 59 := u7x3 (d14106 v h) b1 b2 b540 b411 b539 (neg2 b69)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : v 26 := u9x2 (d19475 v h) b331 b2 b411 (neg2 b69) b283 (neg2 b101) b333 b285
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b85 : ¬ v 85 := u8x1 (d19760 v h) b4 b508 b507 b60 (neg2 b379) b8 b10
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  exact u9x9 (d20168 v h) b85 b576 (neg2 b29) b608 b2 (neg2 b58) b444 (neg2 b5) (neg2 b9)

theorem d20196 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 552 ∨ v 15 ∨ v 11 ∨ v 33 ∨ ¬ v 31 ∨ v 13 ∨ ¬ v 87 ∨ ¬ v 102 ∨ v 59 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b305 : ¬ v 305 := u2x1 h.g24.c2121 (neg2 b401)
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  have b554 : v 554 := u5x1 (d10151 v h) b305 b552 b551 (neg2 b87)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b32 : ¬ v 32 := u4x1 h.g5.c476 (neg2 b31) (neg2 b47) (neg2 b48)
  have b365 : ¬ v 365 := u3x1 h.g32.c2824 (neg2 b554) b32
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d20198 (v : Nat → Prop) (h : Inputs v) : v 217 ∨ v 33 ∨ ¬ v 31 ∨ v 13 ∨ ¬ v 102 ∨ v 94 ∨ ¬ v 93 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ v 576 ∨ v 612 ∨ ¬ v 63 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : ¬ v 217 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b222 : v 222 := u7x6 (d19059 v h) b8 b94 (neg2 b3) b217 b20 (neg2 b17)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b323 : v 323 := u12x0 (d20196 v h) b552 b15 b11 b33 (neg2 b31) b13 (neg2 b87) (neg2 b102) b59 b612 (neg2 b58)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b405 : ¬ v 405 := u5x0 (d19468 v h) (neg2 b323) b612 b33 b584
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u2x1 h.g24.c2135 (neg2 b406)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d20199 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 31 ∨ v 13 ∨ ¬ v 173 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b217 : v 217 := u19x0 (d20198 v h) b33 (neg2 b31) b13 (neg2 b102) b94 (neg2 b93) b20 b59 (neg2 b17) b576 b612 (neg2 b63) (neg2 b2) (neg2 b3) (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b7 : v 7 := u7x0 (d19083 v h) b94 (neg2 b18) b20 (neg2 b2) b212 b222
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b252 : v 252 := u8x6 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b10
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b323 : v 323 := u12x0 (d20196 v h) b552 b15 b11 b33 (neg2 b31) b13 (neg2 b87) (neg2 b102) b59 b612 (neg2 b58)
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b405 : ¬ v 405 := u5x0 (d19468 v h) (neg2 b323) b612 b33 b584
  have b305 : v 305 := u5x0 (d10159 v h) b558 b556 b555 (neg2 b88)
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b578 : v 578 := u6x3 (d10202 v h) b22 (neg2 b305) b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u2x1 h.g24.c2135 (neg2 b406)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d20200 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 339 ∨ v 291 ∨ ¬ v 93 ∨ v 20 ∨ ¬ v 17 ∨ v 27 ∨ v 612 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b257 : v 257 := u12x7 (d19831 v h) b35 b24 b339 (neg2 b101) b27 b444 b21 b20 b291 b443 (neg2 b93)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b317 : ¬ v 317 := u5x1 (d18856 v h) b319 b40 b321 (neg2 b88)
  have b365 : ¬ v 365 := u5x0 (d18855 v h) b367 (neg2 b88) b369 b40
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d20201 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ v 59 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u4x0 (d20085 v h) (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b3 : v 3 := u7x0 (d20158 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d20195 v h) b21 (neg2 b58) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b33 : v 33 := u15x0 (d20199 v h) (neg2 b31) b13 (neg2 b173) b20 b59 (neg2 b17) (neg2 b508) (neg2 b2) (neg2 b3) b21 (neg2 b58) (neg2 b18) (neg2 b6) (neg2 b9)
  have b16 : ¬ v 16 := u17x0 (d20200 v h) (neg2 b33) (neg2 b102) (neg2 b101) b339 b291 (neg2 b93) b20 (neg2 b17) b27 b612 (neg2 b3) b21 (neg2 b58) b444 (neg2 b5) (neg2 b6)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b353 : ¬ v 353 := u5x0 (d18879 v h) b358 b22 b355 (neg2 b93)
  have b305 : ¬ v 305 := u5x0 (d18878 v h) b310 b22 b307 (neg2 b93)
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  exact u5x5 (d10151 v h) b305 b554 b552 b551 (neg2 b87)

theorem d20202 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 313 ∨ ¬ v 94 ∨ v 217 ∨ v 212 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b218 : v 218 := u8x6 (d19565 v h) b223 b217 b8 b20 b222 (neg2 b17) (neg2 b3)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b31 : v 31 := u10x1 (d18055 v h) b23 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b12 : ¬ v 12 := u4x0 h.g2.c222 (neg2 b14) (neg2 b30) (neg2 b31)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20203 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 580 ∨ v 35 ∨ v 13 ∨ ¬ v 102 ∨ v 33 ∨ ¬ v 94 ∨ v 59 ∨ v 27 ∨ v 612 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20204 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 39 ∨ ¬ v 38 ∨ v 13 ∨ v 11 ∨ v 59 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  exact u4x4 h.g6.c530 (neg2 b38) (neg2 b39) (neg2 b46) (neg2 b47)

end Cached8101.AsymSevenEight
