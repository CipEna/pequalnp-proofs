import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup01

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9403 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 54 ∨ v 68 ∨ v 1 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b5 : v 5 := u5x1 h.g5.c634 (neg2 b75) b54 (neg2 b57) b68
  have b47 : v 47 := u5x1 h.g24.c4225 (neg2 b75) b54 (neg2 b63) b68
  have b6 : v 6 := u4x1 h.g5.c664 (neg2 b76) b54 b68
  have b48 : v 48 := u4x1 h.g25.c4255 (neg2 b76) b54 b68
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d9404 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 54 ∨ v 68 ∨ v 1 ∨ ¬ v 43 ∨ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c607 b4 b54 (neg2 b57) b68
  have b48 : v 48 := u4x1 h.g25.c4255 (neg2 b76) b54 b68
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d9405 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 68 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b61 : v 61 := u9x0 (d9402 v h) b54 b68 b1 b62 b42 b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u7x0 (d9403 v h) b54 b68 b1 b42 b36 (neg2 b85)
  have b57 : ¬ v 57 := u9x0 (d9404 v h) b54 b68 b1 (neg2 b43) b4 b81 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b71 : ¬ v 71 := u5x2 h.g27.c4589 (neg2 b50) b1 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  exact u5x5 (d9186 v h) b35 (neg2 b75) b33 (neg2 b61) b34

theorem d9406 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 68 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u8x0 (d9405 v h) b68 (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b71 : ¬ v 71 := u5x2 h.g27.c4589 (neg2 b50) b1 b36 (neg2 b85)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b74 : ¬ v 74 := u5x2 h.g35.c6527 (neg2 b50) b4 b82 (neg2 b88)
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b26 : v 26 := u4x0 h.g39.c7175 (neg2 b75) b81 (neg2 b89)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d9407 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 39 ∨ ¬ v 78 ∨ ¬ v 76 ∨ ¬ v 54 ∨ v 68 ∨ v 1 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b91 : ¬ v 91 := u5x4 h.g47.c8288 (neg2 b54) b35 (neg2 b77) b42
  have b41 : v 41 := u5x1 h.g45.c8011 (neg2 b69) (neg2 b76) b84 b91
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  exact u5x5 h.g21.c3808 (neg2 b77) b42 b40 b61 b68

theorem d9408 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 34 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 55 ∨ v 68 ∨ v 42 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u4x1 h.g13.c2593 (neg2 b75) b61 b68
  have b40 : v 40 := u5x1 h.g21.c3747 (neg2 b75) (neg2 b55) b61 b42
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  exact u4x4 h.g43.c7671 b27 b34 b81 b48

theorem d9409 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b54 : v 54 := u8x0 (d9405 v h) b68 (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b57 : v 57 := u8x0 (d9406 v h) b68 (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g29.c4778 (neg2 b57) b1 b36 (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b55 : v 55 := u14x0 (d9407 v h) (neg2 b39) (neg2 b78) (neg2 b76) (neg2 b54) b68 b1 (neg2 b43) (neg2 b29) b62 b42 (neg2 b32) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b47 : v 47 := u4x1 h.g24.c4243 (neg2 b75) (neg2 b63) b68
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b61 : v 61 := u9x0 (d9408 v h) b34 (neg2 b47) (neg2 b41) (neg2 b75) (neg2 b55) b68 b42 b81
  have b35 : v 35 := u5x0 (d9186 v h) (neg2 b75) b33 (neg2 b61) b34
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b53 : v 53 := u4x1 h.g23.c4092 b46 (neg2 b63) b49
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b27 : v 27 := u4x1 h.g13.c2617 (neg2 b76) (neg2 b53) b68
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b82 : ¬ v 82 := u5x0 h.g17.c3259 b33 (neg2 b54) b62 b69
  have b48 : ¬ v 48 := u4x3 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27)
  exact u4x4 h.g43.c7806 (neg2 b54) b34 b82 b48

theorem d9410 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u7x0 (d9409 v h) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b83 : ¬ v 83 := u5x0 h.g17.c3287 b34 (neg2 b54) b62 (neg2 b68)
  have b31 : v 31 := u4x0 h.g15.c3104 (neg2 b54) b34 (neg2 b68)
  have b74 : ¬ v 74 := u5x2 h.g36.c6716 (neg2 b57) b4 b83 (neg2 b88)
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b24 : v 24 := u4x0 h.g33.c5850 b74 b38 b45
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24) (neg2 b31)

theorem d9411 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 44 ∨ v 37 ∨ v 45 ∨ v 38 ∨ ¬ v 30 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u4x0 h.g33.c5796 b71 b38 b45
  have b2 : v 2 := u4x0 h.g31.c5148 b71 b37 b44
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b3) (neg2 b31)

theorem d9412 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 1 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u5x0 h.g27.c4589 b1 (neg2 b71) b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4778 b1 (neg2 b71) b36 (neg2 b85)
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d9416 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 31 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9412 v h) b1 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b73 : ¬ v 73 := u4x2 h.g34.c6399 (neg2 b69) b38 b45
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b17 : ¬ v 17 := u4x2 h.g2.c254 (neg2 b15) (neg2 b29) (neg2 b31)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b80 : v 80 := u4x2 h.g35.c6491 b18 b73 (neg2 b88)
  exact u5x5 h.g11.c2064 (neg2 b80) b17 b55 b62 b21

theorem d9417 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 15 ∨ ¬ v 59 ∨ v 54 ∨ ¬ v 43 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b21 : v 21 := u4x1 h.g11.c1986 (neg2 b77) b54 (neg2 b59)
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d9418 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9412 v h) b1 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b55 : v 55 := u8x0 (d9416 v h) (neg2 b31) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  have b54 : ¬ v 54 := u8x1 (d9410 v h) (neg2 b55) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b59 : v 59 := u4x2 h.g19.c3585 b38 (neg2 b55) b42
  have b73 : ¬ v 73 := u4x2 h.g33.c6021 (neg2 b55) b38 b45
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b80 : v 80 := u4x2 h.g35.c6491 b18 b73 (neg2 b88)
  have b77 : ¬ v 77 := u8x0 (d9417 v h) (neg2 b15) (neg2 b59) b54 (neg2 b43) b42 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g34.c6417 b45 b77 b38
  have b56 : ¬ v 56 := u5x2 h.g25.c4369 (neg2 b80) b45 (neg2 b63) b69
  exact u5x5 h.g7.c904 (neg2 b85) b1 b56 (neg2 b57) b70

theorem d9420 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 91 ∨ v 42 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u5x0 h.g47.c8288 b35 (neg2 b77) b42 (neg2 b91)
  have b61 : ¬ v 61 := u5x0 h.g48.c8477 b35 (neg2 b77) b42 (neg2 b91)
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d9422 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 1 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x0 h.g47.c8324 b42 b35 (neg2 b91)
  have b77 : ¬ v 77 := u4x3 (d9420 v h) b35 (neg2 b91) b42
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  exact u4x4 h.g31.c5093 (neg2 b69) b36 b77 (neg2 b85)

theorem d9423 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 31 ∨ ¬ v 39 ∨ ¬ v 78 ∨ ¬ v 68 ∨ v 1 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b71 : ¬ v 71 := u5x0 (d9412 v h) b1 b42 b36 (neg2 b85)
  have b7 : v 7 := u4x0 h.g45.c8063 b71 b42 (neg2 b91)
  have b35 : v 35 := u8x0 (d9422 v h) (neg2 b91) (neg2 b78) b1 b62 b42 b36 (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b55 : v 55 := u5x2 h.g6.c712 (neg2 b78) b1 b62 b69
  have b5 : v 5 := u5x2 h.g6.c730 (neg2 b78) b1 b62 b69
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  exact u4x4 h.g16.c3113 b31 b33 b34 (neg2 b68)

theorem d9424 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 84 ∨ v 31 ∨ ¬ v 39 ∨ ¬ v 68 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u4x2 h.g26.c4485 (neg2 b84) b49 b62
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b34 : v 34 := u4x2 h.g16.c3113 b31 b33 (neg2 b68)
  exact u4x4 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34) (neg2 b41)

theorem d9425 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 39 ∨ ¬ v 85 ∨ ¬ v 78 ∨ ¬ v 68 ∨ v 1 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b91 : ¬ v 91 := u13x0 (d9423 v h) b31 (neg2 b39) (neg2 b78) (neg2 b68) b1 (neg2 b43) (neg2 b29) b62 b42 (neg2 b32) b36 (neg2 b85)
  have b84 : v 84 := u4x2 h.g34.c6373 (neg2 b68) b31 b91
  have b49 : v 49 := u11x0 (d9424 v h) (neg2 b84) b31 (neg2 b39) (neg2 b68) (neg2 b43) (neg2 b29) b62 b42 (neg2 b32) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  exact u4x4 h.g40.c7371 (neg2 b63) b47 (neg2 b75) b40

theorem d9426 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u8x1 (d9400 v h) (neg2 b29) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u7x0 (d9409 v h) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9412 v h) b1 b42 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b31 : ¬ v 31 := u7x0 (d9418 v h) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  exact u12x12 (d9425 v h) b31 (neg2 b39) (neg2 b85) (neg2 b78) (neg2 b68) b1 (neg2 b43) (neg2 b29) b62 b42 (neg2 b32) b36

theorem d9427 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 84 ∨ v 91 ∨ ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 68 ∨ v 43 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : ¬ v 54 := u4x2 h.g17.c3315 (neg2 b84) b35 b62
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b61 : v 61 := u5x3 h.g20.c3738 (neg2 b75) b40 b54 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  have b56 : ¬ v 56 := u5x2 h.g25.c4312 (neg2 b78) b43 b62 b69
  exact u4x4 h.g18.c3473 (neg2 b90) b34 b56 (neg2 b68)

theorem d9428 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 35 ∨ v 91 ∨ ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 68 ∨ v 31 ∨ ¬ v 29 ∨ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u4x2 h.g34.c6373 (neg2 b68) b31 b91
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b33 : v 33 := u4x1 h.g16.c3113 b31 b34 (neg2 b68)
  have b52 : v 52 := u4x1 h.g15.c3095 b31 b34 (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b21 : v 21 := u4x1 h.g11.c2181 (neg2 b84) (neg2 b52) b62
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  exact u5x5 h.g11.c2017 (neg2 b78) b15 (neg2 b52) b62 b69

theorem d9429 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 68 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b84 : v 84 := u4x2 h.g34.c6373 (neg2 b68) b31 b91
  have b80 : ¬ v 80 := u4x2 h.g34.c6376 (neg2 b68) b31 b91
  have b35 : v 35 := u12x0 (d9427 v h) (neg2 b84) b91 (neg2 b78) (neg2 b39) (neg2 b68) b43 b62 b42 (neg2 b32) b36 (neg2 b85)
  have b55 : ¬ v 55 := u13x0 (d9428 v h) (neg2 b35) b91 (neg2 b78) (neg2 b39) (neg2 b68) b31 (neg2 b29) b62 b42 (neg2 b32) b36 (neg2 b85)
  have b21 : v 21 := u4x1 h.g11.c2172 (neg2 b84) b55 b62
  have b28 : v 28 := u4x1 h.g14.c2820 (neg2 b84) b55 b62
  have b18 : ¬ v 18 := u4x0 h.g2.c270 (neg2 b32) (neg2 b21) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b74 : ¬ v 74 := u4x1 h.g35.c6500 b18 b80 (neg2 b88)
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9430 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 35 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 1 ∨ ¬ v 68 ∨ v 31 ∨ v 62 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b80 : ¬ v 80 := u5x0 h.g16.c3197 b31 b55 b62 (neg2 b68)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b21 : v 21 := u4x0 h.g46.c8120 (neg2 b77) b80 (neg2 b91)
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b18 : ¬ v 18 := u4x0 h.g2.c270 (neg2 b32) (neg2 b21) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b74 : ¬ v 74 := u4x1 h.g35.c6500 b18 b80 (neg2 b88)
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9431 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 39 ∨ ¬ v 68 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9412 v h) b1 b42 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b91 : v 91 := u10x0 (d9429 v h) (neg2 b78) (neg2 b39) (neg2 b68) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u8x0 (d9422 v h) (neg2 b91) (neg2 b78) b1 b62 b42 b36 (neg2 b85)
  have b55 : v 55 := u12x0 (d9430 v h) (neg2 b35) (neg2 b91) (neg2 b78) b1 (neg2 b68) b31 b62 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  have b77 : ¬ v 77 := u4x2 h.g47.c8315 (neg2 b55) b42 (neg2 b91)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x2 h.g6.c721 (neg2 b78) b1 b62 b69
  exact u4x4 h.g23.c4009 b43 b50 (neg2 b63) b64

theorem d9432 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 43 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x0 h.g47.c8324 b42 b35 (neg2 b91)
  have b77 : ¬ v 77 := u4x3 (d9420 v h) b35 (neg2 b91) b42
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  exact u4x4 h.g31.c5093 (neg2 b69) b36 b77 (neg2 b85)

theorem d9433 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 68 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : v 1 := u9x0 (d9431 v h) (neg2 b39) (neg2 b68) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b91 : v 91 := u10x0 (d9429 v h) (neg2 b78) (neg2 b39) (neg2 b68) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u8x0 (d9432 v h) (neg2 b91) (neg2 b78) b43 b62 b42 b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  exact u5x5 h.g25.c4303 (neg2 b78) b43 b55 b62 b69

theorem d9434 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 43 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : ¬ v 56 := u5x0 h.g28.c4751 b43 (neg2 b71) b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4940 b43 (neg2 b71) b36 (neg2 b85)
  exact u5x5 h.g21.c3819 (neg2 b85) b36 b56 b63 b42

theorem d9435 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3828 (neg2 b85) b36 b63 b42
  have b40 : v 40 := u5x2 h.g21.c3837 (neg2 b85) b36 b63 b42
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x2 h.g7.c991 (neg2 b88) b4 b63 b70
  have b87 : ¬ v 87 := u5x0 h.g18.c3403 b31 b33 b63 b70
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b35 : v 35 := u4x3 h.g16.c3114 b31 b33 b34
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  exact u5x5 h.g11.c2009 (neg2 b78) b15 b55 b62 (neg2 b66)

theorem d9436 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 77 ∨ v 70 ∨ v 55 ∨ ¬ v 35 ∨ ¬ v 63 ∨ ¬ v 39 ∨ ¬ v 78 ∨ v 43 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 32 ∨ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  have b5 : v 5 := u5x2 h.g8.c1003 (neg2 b88) b4 (neg2 b57) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b1 : v 1 := u5x1 h.g6.c716 (neg2 b78) b55 (neg2 b57) (neg2 b64)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  exact u5x5 h.g48.c8368 (neg2 b57) b7 (neg2 b77) b42 b90

theorem d9437 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 33 ∨ ¬ v 77 ∨ v 70 ∨ v 55 ∨ ¬ v 35 ∨ v 31 ∨ ¬ v 78 ∨ ¬ v 29 ∨ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b87 : ¬ v 87 := u5x0 h.g18.c3409 b31 b33 b34 b70
  have b15 : v 15 := u5x1 h.g11.c2009 (neg2 b78) b55 b62 (neg2 b66)
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  exact u4x4 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21) (neg2 b35)

theorem d9438 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 35 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u7x0 (d9435 v h) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b68 : ¬ v 68 := u9x2 (d9433 v h) (neg2 b78) (neg2 b39) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b50 : v 50 := u15x0 (d9436 v h) (neg2 b77) b70 b55 (neg2 b35) (neg2 b63) (neg2 b39) (neg2 b78) b43 (neg2 b29) b42 (neg2 b32) b4 b36 (neg2 b88)
  have b57 : ¬ v 57 := u5x3 h.g7.c994 (neg2 b88) b4 (neg2 b50) b70
  have b6 : v 6 := u4x1 h.g5.c673 (neg2 b76) (neg2 b50) b68
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b34 : v 34 := u11x0 (d9437 v h) b33 (neg2 b77) b70 b55 (neg2 b35) b31 (neg2 b78) (neg2 b29) b62 b42
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d9439 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 34 ∨ ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 63 ∨ v 68 ∨ v 43 ∨ v 42 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b47 : v 47 := u4x1 h.g24.c4243 (neg2 b75) (neg2 b63) b68
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b5 : v 5 := u4x1 h.g5.c652 (neg2 b75) (neg2 b57) b68
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b50 : ¬ v 50 := u5x2 h.g6.c697 (neg2 b77) b7 (neg2 b57) b68
  exact u4x4 h.g23.c4010 b43 b50 (neg2 b63) (neg2 b70)

theorem d9440 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u7x0 (d9435 v h) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b68 : ¬ v 68 := u9x2 (d9433 v h) (neg2 b78) (neg2 b39) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u8x0 (d9438 v h) (neg2 b35) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b77 : ¬ v 77 := u10x0 (d9439 v h) b34 (neg2 b55) (neg2 b35) (neg2 b63) b68 b43 b42 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b56 : ¬ v 56 := u5x2 h.g25.c4312 (neg2 b78) b43 b62 b69
  exact u5x5 h.g7.c985 (neg2 b88) b4 b56 (neg2 b57) b70

theorem d9441 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 35 ∨ ¬ v 76 ∨ v 68 ∨ v 31 ∨ ¬ v 39 ∨ v 42 ∨ ¬ v 32 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b5 : v 5 := u4x1 h.g5.c652 (neg2 b75) (neg2 b57) b68
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b26 : v 26 := u4x0 h.g39.c7175 (neg2 b75) b81 (neg2 b89)
  have b54 : ¬ v 54 := u4x1 h.g15.c3105 b31 b34 b35
  exact u5x5 (d9154 v h) b68 (neg2 b26) (neg2 b76) (neg2 b5) b54

theorem d9442 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b68 : ¬ v 68 := u9x2 (d9433 v h) (neg2 b78) (neg2 b39) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u7x0 (d9435 v h) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b35 : ¬ v 35 := u7x0 (d9440 v h) b31 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b91 : ¬ v 91 := u8x1 (d9432 v h) b35 (neg2 b78) b43 b62 b42 b36 (neg2 b85)
  have b55 : ¬ v 55 := u11x0 (d9441 v h) b35 (neg2 b76) b68 b31 (neg2 b39) b42 (neg2 b32) b81 b36 (neg2 b85)
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b38 : v 38 := u4x1 h.g34.c6406 (neg2 b69) b31 b91
  have b41 : v 41 := u4x1 h.g45.c8017 (neg2 b69) (neg2 b76) b91
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b54 : ¬ v 54 := u4x1 h.g15.c3105 b31 b34 b35
  have b83 : ¬ v 83 := u5x0 h.g17.c3279 b34 b55 b62 b35
  have b48 : v 48 := u5x1 h.g24.c4252 (neg2 b76) b54 (neg2 b63) b68
  have b45 : v 45 := u4x1 h.g34.c6240 (neg2 b63) b31 b83
  exact u4x4 h.g4.c434 (neg2 b38) (neg2 b45) (neg2 b41) (neg2 b48)

theorem d9443 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 76 ∨ ¬ v 63 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u5x1 h.g24.c4252 (neg2 b76) b54 (neg2 b63) b68
  have b20 : v 20 := u4x1 h.g11.c1960 (neg2 b76) b54 b68
  exact u4x4 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b21) (neg2 b49)

theorem d9444 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 34 ∨ ¬ v 77 ∨ v 70 ∨ ¬ v 69 ∨ v 35 ∨ ¬ v 39 ∨ v 42 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b33 : v 33 := u5x1 h.g18.c3454 (neg2 b89) (neg2 b54) b34 b70
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  exact u5x5 h.g21.c3809 (neg2 b77) b42 b40 b61 (neg2 b69)

theorem d9445 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 84 ∨ v 70 ∨ ¬ v 69 ∨ v 91 ∨ v 35 ∨ ¬ v 39 ∨ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b54 : ¬ v 54 := u9x0 (d9444 v h) b34 (neg2 b77) b70 (neg2 b69) b35 (neg2 b39) b42 (neg2 b32)
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b33 : v 33 := u4x2 h.g18.c3492 (neg2 b90) b34 b35
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  exact u5x5 h.g41.c7525 (neg2 b69) b40 (neg2 b75) b84 b91

theorem d9446 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 35 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b91 : ¬ v 91 := u8x1 (d9432 v h) b35 (neg2 b78) b43 b62 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b31 : v 31 := u6x0 (d9442 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b34 : v 34 := u12x0 (d9445 v h) b84 b70 (neg2 b69) b91 b35 (neg2 b39) b43 b42 (neg2 b32) b36 (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b52 : v 52 := u4x1 h.g19.c3582 b38 b41 b42
  exact u5x5 h.g12.c2293 (neg2 b88) b18 (neg2 b52) b20 b70

theorem d9447 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b91 : ¬ v 91 := u8x1 (d9432 v h) b35 (neg2 b78) b43 b62 b42 b36 (neg2 b85)
  have b55 : v 55 := u7x0 (d9446 v h) b35 b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b56 : ¬ v 56 := u5x2 h.g25.c4312 (neg2 b78) b43 b62 b69
  exact u4x4 h.g18.c3474 (neg2 b90) b34 b56 b35

theorem d9448 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 63 ∨ ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 43 ∨ ¬ v 29 ∨ v 62 ∨ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : ¬ v 56 := u5x2 h.g25.c4312 (neg2 b78) b43 b62 b69
  have b70 : v 70 := u5x4 h.g7.c985 (neg2 b88) b4 b56 (neg2 b57)
  have b7 : v 7 := u5x4 h.g7.c987 (neg2 b88) b4 b56 (neg2 b57)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b1 : ¬ v 1 := u4x0 h.g0.c69 (neg2 b29) (neg2 b7) (neg2 b35)
  exact u5x5 h.g6.c724 (neg2 b78) b1 (neg2 b50) (neg2 b57) b69

theorem d9449 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u6x0 (d9447 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b31 : v 31 := u6x0 (d9442 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b69 : v 69 := u10x0 (d9448 v h) (neg2 b63) (neg2 b57) (neg2 b35) (neg2 b78) b43 (neg2 b29) b62 b4 (neg2 b88)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b91 : ¬ v 91 := u4x3 h.g47.c8315 (neg2 b55) b42 (neg2 b77)
  have b68 : v 68 := u10x5 (d9439 v h) (neg2 b77) b34 (neg2 b55) (neg2 b35) (neg2 b63) b43 b42 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  have b26 : v 26 := u4x0 h.g39.c7175 (neg2 b75) b81 (neg2 b89)
  have b83 : ¬ v 83 := u4x2 h.g45.c7996 (neg2 b68) b34 b91
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  have b74 : ¬ v 74 := u5x2 h.g37.c6878 (neg2 b63) b46 b83 (neg2 b88)
  have b24 : v 24 := u4x0 h.g33.c5844 b74 b81 b45
  exact u4x4 h.g2.c328 (neg2 b24) (neg2 b31) (neg2 b26) (neg2 b33)

theorem d9450 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u6x0 (d9426 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 (d9434 v h) b43 b42 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b31 : v 31 := u6x0 (d9442 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b35 : v 35 := u6x0 (d9447 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d9449 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u5x4 h.g25.c4305 (neg2 b78) b43 b55 b62
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  have b3 : v 3 := u4x0 h.g33.c5796 b71 b38 b45
  have b1 : ¬ v 1 := u4x0 h.g0.c65 (neg2 b29) (neg2 b3) (neg2 b31)
  have b7 : ¬ v 7 := u4x2 h.g0.c78 (neg2 b3) (neg2 b31) (neg2 b35)
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d9451 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 64 ∨ v 70 ∨ ¬ v 49 ∨ v 43 ∨ ¬ v 42 ∨ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u4x1 h.g23.c4009 b43 (neg2 b63) b64
  have b47 : v 47 := u4x1 h.g23.c4027 b43 (neg2 b63) b64
  have b57 : ¬ v 57 := u5x3 h.g7.c994 (neg2 b88) b4 (neg2 b50) b70
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d9452 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 62 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b49 : v 49 := u5x4 h.g25.c4305 (neg2 b78) b43 b55 b62
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x4 h.g6.c713 (neg2 b78) b1 b55 b62
  have b7 : v 7 := u5x4 h.g6.c714 (neg2 b78) b1 b55 b62
  have b63 : ¬ v 63 := u9x0 (d9451 v h) b64 b70 (neg2 b49) b43 (neg2 b42) b4 b36 (neg2 b88)
  have b40 : v 40 := u5x2 h.g21.c3836 (neg2 b85) b36 b63 (neg2 b69)
  have b5 : v 5 := u5x2 h.g8.c1000 (neg2 b88) b4 b63 b70
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d9453 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 84 ∨ v 70 ∨ ¬ v 49 ∨ ¬ v 69 ∨ v 43 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3818 (neg2 b85) b36 b63 (neg2 b69)
  have b40 : v 40 := u5x2 h.g21.c3836 (neg2 b85) b36 b63 (neg2 b69)
  have b50 : ¬ v 50 := u5x2 h.g7.c991 (neg2 b88) b4 b63 b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b48 : v 48 := u5x3 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b68
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d9454 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 64 ∨ ¬ v 76 ∨ ¬ v 1 ∨ ¬ v 39 ∨ v 71 ∨ ¬ v 77 ∨ ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 29 ∨ v 62 ∨ v 55 ∨ ¬ v 42 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b3 : ¬ v 3 := u4x2 h.g0.c65 (neg2 b1) (neg2 b29) (neg2 b31)
  have b87 : ¬ v 87 := u4x3 h.g33.c5795 b3 b71 b38
  have b80 : ¬ v 80 := u5x0 h.g6.c767 b3 b55 b62 (neg2 b64)
  have b21 : v 21 := u4x0 h.g46.c8119 (neg2 b77) b80 b87
  have b20 : v 20 := u4x0 h.g42.c7633 (neg2 b76) b80 b87
  have b41 : ¬ v 41 := u4x1 h.g2.c294 (neg2 b20) (neg2 b21) (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g2.c315 (neg2 b20) (neg2 b21) (neg2 b49)
  exact u4x4 h.g45.c8019 (neg2 b69) b41 (neg2 b76) b48

theorem d9455 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ v 35 ∨ ¬ v 39 ∨ v 70 ∨ ¬ v 69 ∨ v 62 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  have b54 : v 54 := u4x2 h.g21.c3770 (neg2 b76) b41 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b82 : v 82 := u4x2 h.g47.c8291 (neg2 b54) b35 (neg2 b91)
  exact u4x4 h.g17.c3270 (neg2 b82) b33 b62 b35

theorem d9456 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b69 : v 69 := u5x4 h.g25.c4303 (neg2 b78) b43 b55 b62
  have b49 : v 49 := u5x4 h.g25.c4305 (neg2 b78) b43 b55 b62
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b1 : v 1 := u9x0 (d9452 v h) b62 b55 b43 (neg2 b78) (neg2 b42) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u10x0 (d9453 v h) b84 b70 (neg2 b49) (neg2 b69) b43 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b64 : v 64 := u9x1 (d9451 v h) (neg2 b63) b70 (neg2 b49) b43 (neg2 b42) b4 b36 (neg2 b88)
  have b31 : ¬ v 31 := u14x0 (d9454 v h) (neg2 b64) (neg2 b76) (neg2 b1) (neg2 b39) b71 (neg2 b77) (neg2 b49) (neg2 b69) (neg2 b29) b62 b55 (neg2 b42) (neg2 b32)
  have b41 : v 41 := u10x0 (d9455 v h) (neg2 b76) b35 (neg2 b39) b70 (neg2 b69) b62 (neg2 b32) b36 (neg2 b85)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  exact u4x4 h.g15.c3105 b31 (neg2 b54) b34 b35

theorem d9457 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u8x0 (d9456 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b70 : ¬ v 70 := u5x4 h.g25.c4307 (neg2 b78) b43 b55 (neg2 b63)
  have b49 : v 49 := u5x4 h.g25.c4308 (neg2 b78) b43 b55 (neg2 b63)
  have b69 : v 69 := u5x4 h.g25.c4306 (neg2 b78) b43 b55 (neg2 b63)
  have b64 : v 64 := u9x1 (d9451 v h) (neg2 b63) b70 (neg2 b49) b43 (neg2 b42) b4 b36 (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b67 : v 67 := u4x3 h.g23.c4099 b46 (neg2 b56) (neg2 b63)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b60 : v 60 := u4x2 h.g4.c506 b4 (neg2 b50) (neg2 b64)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b84 : v 84 := u5x3 h.g41.c7500 (neg2 b68) b33 (neg2 b75) b47
  exact u5x5 h.g14.c2822 (neg2 b84) b28 b55 (neg2 b60) (neg2 b67)

theorem d9458 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 48 ∨ v 69 ∨ ¬ v 64 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 40 ∨ v 63 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 76 ∨ v 55 ∨ ¬ v 42 ∨ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b6 : v 6 := u5x1 h.g44.c7882 (neg2 b64) (neg2 b76) b41 b91
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b39) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b53 : ¬ v 53 := u5x2 h.g14.c2937 (neg2 b88) b25 b63 b28
  have b90 : ¬ v 90 := u4x3 h.g43.c7661 b27 (neg2 b76) b81
  have b83 : ¬ v 83 := u4x0 h.g14.c2797 b27 b55 b69
  have b60 : v 60 := u4x2 h.g4.c498 b4 b53 b7
  exact u5x5 h.g48.c8452 (neg2 b60) b28 b35 b83 b90

theorem d9459 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u8x0 (d9457 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u8x0 (d9456 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b5 : v 5 := u5x2 h.g8.c1000 (neg2 b88) b4 b63 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c991 (neg2 b88) b4 b63 b70
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b48 : v 48 := u5x3 h.g25.c4309 (neg2 b78) b43 b55 b69
  have b49 : ¬ v 49 := u16x0 (d9458 v h) (neg2 b48) b69 (neg2 b64) b33 (neg2 b5) (neg2 b40) b63 b35 (neg2 b39) (neg2 b76) b55 (neg2 b42) b4 b81 (neg2 b88)
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b82 : v 82 := u5x3 h.g47.c8344 (neg2 b56) b49 b35 b89
  have b77 : v 77 := u5x2 h.g37.c6896 (neg2 b64) b4 b84 (neg2 b88)
  have b61 : ¬ v 61 := u4x2 h.g17.c3271 (neg2 b82) b33 b69
  exact u4x4 h.g25.c4287 (neg2 b77) b49 (neg2 b56) b61

theorem d9460 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 49 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 63 ∨ v 35 ∨ ¬ v 29 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u5x2 h.g8.c1001 (neg2 b88) b4 b63 (neg2 b64)
  have b50 : ¬ v 50 := u5x2 h.g7.c992 (neg2 b88) b4 b63 (neg2 b64)
  have b56 : v 56 := u5x2 h.g7.c983 (neg2 b88) b4 b63 (neg2 b64)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b1 : v 1 := u5x1 h.g6.c716 (neg2 b78) b55 (neg2 b57) (neg2 b64)
  have b33 : v 33 := u4x1 h.g17.c3273 (neg2 b82) (neg2 b61) b35
  exact u4x4 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5) (neg2 b33)

theorem d9461 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 69 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 63 ∨ ¬ v 39 ∨ ¬ v 76 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  have b64 : ¬ v 64 := u12x0 (d9460 v h) b49 (neg2 b77) (neg2 b70) b63 b35 (neg2 b29) b55 b43 (neg2 b78) b4 (neg2 b88)
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b7 : v 7 := u5x4 h.g7.c993 (neg2 b88) b4 (neg2 b50) b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b67 : ¬ v 67 := u5x4 h.g14.c2945 (neg2 b88) b25 b26 b63
  have b60 : v 60 := u4x2 h.g4.c505 b4 (neg2 b50) b67
  have b6 : v 6 := u4x2 h.g4.c511 b4 (neg2 b50) b67
  have b22 : v 22 := u5x1 h.g13.c2659 (neg2 b78) b55 (neg2 b60) b69
  have b82 : ¬ v 82 := u4x0 h.g14.c2785 b26 (neg2 b60) b69
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b1 : ¬ v 1 := u4x0 h.g0.c48 (neg2 b22) (neg2 b7) (neg2 b28)
  have b75 : v 75 := u5x2 h.g27.c4573 (neg2 b50) b1 b82 b89
  have b90 : ¬ v 90 := u4x3 h.g43.c7661 b27 (neg2 b76) b81
  have b83 : ¬ v 83 := u4x0 h.g14.c2797 b27 b55 b69
  exact u5x5 h.g39.c7282 (neg2 b60) b26 (neg2 b75) b83 b90

theorem d9462 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 41 ∨ ¬ v 49 ∨ ¬ v 48 ∨ v 63 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 32 ∨ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b7 : v 7 := u5x4 h.g7.c993 (neg2 b88) b4 (neg2 b50) b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  exact u5x5 h.g43.c7693 (neg2 b50) b6 (neg2 b76) b41 b89

theorem d9463 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 63 ∨ ¬ v 39 ∨ ¬ v 76 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b48 : v 48 := u5x3 h.g25.c4310 (neg2 b78) b43 b55 (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b64 : v 64 := u13x0 (d9462 v h) b41 (neg2 b49) (neg2 b48) b63 b35 (neg2 b39) (neg2 b76) (neg2 b62) (neg2 b32) b4 b36 (neg2 b88)
  have b5 : v 5 := u5x2 h.g8.c1001 (neg2 b88) b4 b63 (neg2 b64)
  have b50 : ¬ v 50 := u5x2 h.g7.c992 (neg2 b88) b4 b63 (neg2 b64)
  have b56 : v 56 := u5x2 h.g7.c983 (neg2 b88) b4 b63 (neg2 b64)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b60 : v 60 := u4x2 h.g23.c4097 b46 (neg2 b56) (neg2 b70)
  have b53 : v 53 := u4x1 h.g4.c500 b4 (neg2 b57) (neg2 b64)
  have b1 : v 1 := u5x1 h.g6.c716 (neg2 b78) b55 (neg2 b57) (neg2 b64)
  have b28 : v 28 := u4x1 h.g13.c2643 (neg2 b77) (neg2 b53) (neg2 b60)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  exact u5x5 h.g43.c7774 (neg2 b53) b27 (neg2 b76) b41 b89

theorem d9464 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b62 : v 62 := u8x0 (d9456 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b63 : ¬ v 63 := u8x0 (d9457 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u8x0 (d9459 v h) b55 b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u5x2 h.g31.c5120 (neg2 b70) b43 b36 (neg2 b85)
  have b49 : ¬ v 49 := u16x0 (d9463 v h) (neg2 b77) (neg2 b70) b63 (neg2 b39) (neg2 b76) (neg2 b29) (neg2 b62) b55 b43 (neg2 b78) (neg2 b42) (neg2 b32) b4 b36 (neg2 b88)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b64 : ¬ v 64 := u12x0 (d9460 v h) b49 (neg2 b77) (neg2 b70) b63 b35 (neg2 b29) b55 b43 (neg2 b78) b4 (neg2 b88)
  have b69 : v 69 := u18x1 (d9461 v h) b49 (neg2 b77) (neg2 b70) b63 (neg2 b39) (neg2 b76) (neg2 b29) (neg2 b62) b55 b43 (neg2 b78) (neg2 b42) (neg2 b32) b4 b81 b36 (neg2 b88)
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b57 : v 57 := u4x2 h.g23.c4016 b43 (neg2 b56) (neg2 b70)
  have b67 : ¬ v 67 := u5x4 h.g14.c2945 (neg2 b88) b25 b26 b63
  exact u4x4 h.g4.c508 b4 (neg2 b50) (neg2 b57) b67

theorem d9465 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 5 ∨ ¬ v 77 ∨ ¬ v 70 ∨ ¬ v 64 ∨ ¬ v 62 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b33 : v 33 := u4x1 h.g17.c3273 (neg2 b82) (neg2 b61) b35
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b90 : ¬ v 90 := u5x4 h.g44.c7886 (neg2 b64) b6 b34 b84
  exact u4x4 h.g40.c7342 (neg2 b62) b40 (neg2 b75) b90

theorem d9466 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 77 ∨ ¬ v 70 ∨ ¬ v 64 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 55 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b5 : v 5 := u5x2 h.g8.c1001 (neg2 b88) b4 b63 (neg2 b64)
  have b50 : ¬ v 50 := u5x2 h.g7.c992 (neg2 b88) b4 b63 (neg2 b64)
  have b56 : v 56 := u5x2 h.g7.c983 (neg2 b88) b4 b63 (neg2 b64)
  have b48 : v 48 := u4x2 h.g23.c4013 b43 b50 (neg2 b70)
  have b49 : v 49 := u12x0 (d9465 v h) (neg2 b48) (neg2 b56) (neg2 b5) (neg2 b77) (neg2 b70) (neg2 b64) (neg2 b62) b35 (neg2 b39) (neg2 b75) (neg2 b32)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b90 : ¬ v 90 := u4x3 h.g44.c7829 (neg2 b55) b41 (neg2 b76)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b40 : v 40 := u4x1 h.g40.c7342 (neg2 b62) (neg2 b75) b90
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d9467 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 56 ∨ ¬ v 76 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u4x1 h.g18.c3474 (neg2 b90) b56 b35
  have b41 : v 41 := u4x1 h.g44.c7829 (neg2 b55) (neg2 b76) (neg2 b90)
  exact u4x4 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34) (neg2 b41)

theorem d9468 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u7x0 (d9464 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3533 b36 (neg2 b55) (neg2 b62)
  have b70 : v 70 := u5x4 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62)
  have b77 : v 77 := u5x2 h.g31.c5120 (neg2 b70) b43 b36 (neg2 b85)
  have b63 : v 63 := u14x0 (d9466 v h) (neg2 b77) (neg2 b70) (neg2 b64) (neg2 b76) (neg2 b62) (neg2 b39) (neg2 b75) (neg2 b55) b43 (neg2 b42) (neg2 b32) b4 (neg2 b88)
  have b47 : v 47 := u4x1 h.g24.c4244 (neg2 b75) (neg2 b63) (neg2 b70)
  have b56 : ¬ v 56 := u5x2 h.g25.c4315 (neg2 b78) b43 (neg2 b63) b69
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b60 : v 60 := u4x2 h.g4.c506 b4 (neg2 b50) (neg2 b64)
  have b90 : ¬ v 90 := u7x0 (d9467 v h) b56 (neg2 b76) b35 (neg2 b39) (neg2 b55) (neg2 b32)
  have b40 : v 40 := u4x1 h.g40.c7342 (neg2 b62) (neg2 b75) b90
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b53 : v 53 := u4x1 h.g23.c4092 b46 (neg2 b63) b49
  have b34 : v 34 := u4x1 h.g17.c3301 (neg2 b83) b33 b69
  have b27 : v 27 := u4x1 h.g14.c2806 (neg2 b83) (neg2 b53) b69
  have b22 : v 22 := u5x1 h.g13.c2668 (neg2 b78) (neg2 b53) (neg2 b60) b69
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27) (neg2 b34)

theorem d9469 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 84 ∨ v 33 ∨ ¬ v 76 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  exact u4x4 h.g41.c7508 (neg2 b68) b33 b84 (neg2 b89)

theorem d9470 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 56 ∨ ¬ v 76 ∨ v 62 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b41 : v 41 := u5x0 (d9469 v h) b84 b33 (neg2 b76) (neg2 b55)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b61 : ¬ v 61 := u5x3 (d9186 v h) b35 (neg2 b75) b33 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b19 : v 19 := u5x1 h.g10.c1927 (neg2 b75) b54 b61 b68
  have b20 : v 20 := u5x1 h.g11.c1954 (neg2 b76) b54 b61 b68
  exact u4x4 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20) (neg2 b41)

theorem d9471 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 91 ∨ v 40 ∨ v 90 ∨ ¬ v 75 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  exact u5x5 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b61 b68

theorem d9472 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 34 ∨ v 40 ∨ v 90 ∨ ¬ v 76 ∨ ¬ v 63 ∨ v 35 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 42 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u4x1 h.g21.c3787 (neg2 b76) b40 b68
  have b61 : v 61 := u5x3 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b68
  have b54 : ¬ v 54 := u5x3 (d9221 v h) b35 (neg2 b61) b90 b34
  have b48 : v 48 := u5x1 h.g24.c4252 (neg2 b76) b54 (neg2 b63) b68
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  exact u4x4 h.g46.c8157 b28 b35 b81 b49

theorem d9473 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 40 ∨ v 90 ∨ v 56 ∨ ¬ v 76 ∨ ¬ v 63 ∨ v 62 ∨ v 35 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b47 : v 47 := u4x1 h.g40.c7371 (neg2 b63) (neg2 b75) b40
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b33 : v 33 := u6x0 (d9471 v h) b91 b40 b90 (neg2 b75) (neg2 b55)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b68 : v 68 := u11x0 (d9472 v h) b34 b40 b90 (neg2 b76) (neg2 b63) b35 (neg2 b75) (neg2 b55) (neg2 b42) b81
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b41 : v 41 := u5x3 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b91
  have b83 : ¬ v 83 := u4x2 h.g45.c7996 (neg2 b68) b34 b91
  have b49 : v 49 := u4x1 h.g49.c8538 (neg2 b63) b35 (neg2 b84)
  have b74 : ¬ v 74 := u5x2 h.g37.c6878 (neg2 b63) b46 b83 (neg2 b88)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  exact u4x4 h.g14.c2838 (neg2 b84) b28 b26 b62

theorem d9474 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 76 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b90 : ¬ v 90 := u7x0 (d9467 v h) b56 (neg2 b76) b35 (neg2 b39) (neg2 b55) (neg2 b32)
  have b40 : ¬ v 40 := u9x0 (d9470 v h) b56 (neg2 b76) b62 b35 (neg2 b39) (neg2 b75) (neg2 b55) (neg2 b32)
  have b47 : v 47 := u4x1 h.g40.c7371 (neg2 b63) (neg2 b75) b40
  have b34 : v 34 := u16x0 (d9473 v h) b40 b90 b56 (neg2 b76) (neg2 b63) b62 b35 (neg2 b75) (neg2 b29) (neg2 b55) (neg2 b42) (neg2 b32) b81 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : v 48 := u4x3 h.g44.c7830 (neg2 b55) b41 (neg2 b76)
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b84 : ¬ v 84 := u5x0 h.g17.c3323 b35 b33 b62 (neg2 b68)
  exact u4x4 h.g41.c7508 (neg2 b68) b33 b84 (neg2 b89)

theorem d9475 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u7x0 (d9468 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u7x0 (d9464 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b56 : v 56 := u13x0 (d9474 v h) (neg2 b76) (neg2 b63) b62 (neg2 b39) (neg2 b75) (neg2 b29) (neg2 b55) (neg2 b42) (neg2 b32) b81 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u5x4 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b62
  have b70 : ¬ v 70 := u5x4 h.g25.c4313 (neg2 b78) b43 (neg2 b56) b62
  have b69 : v 69 := u5x4 h.g25.c4312 (neg2 b78) b43 (neg2 b56) b62
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u10x0 (d9455 v h) (neg2 b76) b35 (neg2 b39) b70 (neg2 b69) b62 (neg2 b32) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3530 b36 (neg2 b55) (neg2 b69)
  have b67 : v 67 := u4x3 h.g23.c4099 b46 (neg2 b56) (neg2 b63)
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b53 : v 53 := u4x1 h.g4.c500 b4 (neg2 b57) (neg2 b64)
  have b27 : v 27 := u4x1 h.g13.c2618 (neg2 b76) (neg2 b53) (neg2 b67)
  have b68 : v 68 := u5x4 h.g25.c4261 (neg2 b76) b48 (neg2 b56) (neg2 b63)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  exact u5x5 h.g14.c2828 (neg2 b84) b28 (neg2 b53) b62 (neg2 b67)

theorem d9476 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ ¬ v 57 ∨ ¬ v 41 ∨ v 56 ∨ ¬ v 47 ∨ v 69 ∨ v 63 ∨ v 62 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 42 ∨ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b7 : v 7 := u5x4 h.g7.c984 (neg2 b88) b4 b56 b63
  have b5 : v 5 := u5x1 h.g39.c7207 (neg2 b57) (neg2 b75) b40 b90
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b67 : ¬ v 67 := u5x4 h.g14.c2927 (neg2 b88) b25 b56 b63
  have b82 : ¬ v 82 := u4x0 h.g14.c2782 b26 b62 b69
  have b89 : ¬ v 89 := u4x3 h.g39.c7181 b26 (neg2 b75) b40
  have b60 : ¬ v 60 := u5x0 h.g39.c7288 b26 (neg2 b75) b40 b90
  have b53 : v 53 := u4x1 h.g4.c496 b4 b60 b67
  exact u5x5 h.g43.c7777 (neg2 b53) b27 b34 b82 b89

theorem d9477 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b55 : v 55 := u7x0 (d9464 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b62 : ¬ v 62 := u7x0 (d9468 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u7x0 (d9475 v h) b43 (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u5x4 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63
  have b69 : ¬ v 69 := u5x4 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63
  have b47 : v 47 := u5x2 h.g25.c4322 (neg2 b78) b43 b62 (neg2 b70)
  have b56 : ¬ v 56 := u5x2 h.g25.c4313 (neg2 b78) b43 b62 (neg2 b70)
  have b7 : v 7 := u5x4 h.g7.c984 (neg2 b88) b4 b56 b63
  have b64 : ¬ v 64 := u5x4 h.g7.c983 (neg2 b88) b4 b56 b63
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b40 : v 40 := u16x0 (d9476 v h) b34 (neg2 b57) (neg2 b41) b56 (neg2 b47) b69 b63 b62 b35 (neg2 b39) (neg2 b75) (neg2 b42) b4 b81 (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b76 : ¬ v 76 := u9x2 (d9470 v h) (neg2 b40) b56 b62 b35 (neg2 b39) (neg2 b75) (neg2 b55) (neg2 b32)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b83 : ¬ v 83 := u5x0 h.g17.c3297 b34 b33 b62 b35
  exact u5x5 h.g39.c7192 (neg2 b57) b5 b76 b83 b90

theorem d9478 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 56 ∨ v 34 ∨ v 76 ∨ v 62 ∨ v 35 ∨ ¬ v 55 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u5x4 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63
  have b7 : v 7 := u5x4 h.g7.c984 (neg2 b88) b4 b56 b63
  have b64 : ¬ v 64 := u5x4 h.g7.c983 (neg2 b88) b4 b56 b63
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b1 : v 1 := u5x1 h.g29.c4769 (neg2 b57) b76 b36 (neg2 b85)
  have b83 : v 83 := u5x3 h.g36.c6707 (neg2 b57) b4 b76 (neg2 b88)
  have b33 : v 33 := u5x2 h.g17.c3297 (neg2 b83) b34 b62 b35
  have b5 : v 5 := u5x2 h.g7.c868 (neg2 b83) b6 (neg2 b57) b69
  exact u4x4 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5) (neg2 b33)

theorem d9479 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 34 ∨ v 76 ∨ v 62 ∨ v 35 ∨ v 46 ∨ ¬ v 55 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b63 : v 63 := u11x0 (d9478 v h) b56 b34 b76 b62 b35 (neg2 b55) (neg2 b42) b36 (neg2 b88) (neg2 b85)
  have b83 : v 83 := u5x3 h.g37.c6869 (neg2 b63) b46 b76 (neg2 b88)
  have b33 : v 33 := u5x2 h.g17.c3297 (neg2 b83) b34 b62 b35
  have b54 : ¬ v 54 := u5x2 h.g17.c3288 (neg2 b83) b34 b62 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  exact u5x5 h.g24.c4225 (neg2 b75) b47 b54 (neg2 b63) b68

theorem d9480 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 56 ∨ v 34 ∨ v 76 ∨ v 46 ∨ ¬ v 55 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b83 : v 83 := u5x3 h.g37.c6869 (neg2 b63) b46 b76 (neg2 b88)
  have b49 : v 49 := u4x3 h.g23.c4101 b46 (neg2 b56) (neg2 b63)
  have b70 : ¬ v 70 := u4x3 h.g23.c4100 b46 (neg2 b56) (neg2 b63)
  have b48 : v 48 := u4x1 h.g44.c7863 (neg2 b56) b34 (neg2 b83)
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d9481 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 76 ∨ v 62 ∨ ¬ v 55 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b56 : v 56 := u12x0 (d9479 v h) b34 b76 b62 b35 b46 (neg2 b55) (neg2 b43) (neg2 b42) b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u10x0 (d9480 v h) (neg2 b56) b34 b76 b46 (neg2 b55) (neg2 b42) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u5x4 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63
  have b69 : ¬ v 69 := u5x4 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63
  have b48 : v 48 := u4x2 h.g23.c4103 b46 (neg2 b56) (neg2 b70)
  have b60 : v 60 := u4x2 h.g23.c4097 b46 (neg2 b56) (neg2 b70)
  have b22 : v 22 := u5x1 h.g29.c4847 (neg2 b60) b76 (neg2 b78) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b83 : v 83 := u5x3 h.g36.c6789 (neg2 b60) b25 b76 b46
  have b26 : v 26 := u5x2 h.g14.c2809 (neg2 b83) b27 b62 b69
  have b33 : v 33 := u5x2 h.g17.c3297 (neg2 b83) b34 b62 b35
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9482 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 62 ∨ ¬ v 55 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b34 : v 34 := u9x0 (d9481 v h) b76 b62 (neg2 b55) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  have b70 : v 70 := u5x4 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b41
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3536 b36 (neg2 b55) b41
  have b53 : v 53 := u4x1 h.g23.c4094 b46 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4103 b46 b48 (neg2 b70)
  have b63 : v 63 := u5x3 h.g7.c983 (neg2 b88) b4 b56 (neg2 b64)
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b83 : v 83 := u5x3 h.g37.c6869 (neg2 b63) b46 b76 (neg2 b88)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  exact u4x4 h.g14.c2806 (neg2 b83) b27 (neg2 b53) b69

theorem d9483 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 76 ∨ ¬ v 39 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 43 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  exact u4x4 h.g44.c7830 (neg2 b55) b41 (neg2 b76) b48

theorem d9484 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 25 ∨ v 28 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 42 ∨ ¬ v 32 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b63 : ¬ v 63 := u13x2 (d9474 v h) b56 (neg2 b76) b62 (neg2 b39) (neg2 b75) (neg2 b29) (neg2 b55) (neg2 b42) (neg2 b32) b81 (neg2 b88) (neg2 b85)
  exact u5x5 h.g14.c2928 (neg2 b88) b25 b56 b63 b28

theorem d9485 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 55 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b34 : ¬ v 34 := u7x0 (d9483 v h) (neg2 b76) (neg2 b39) (neg2 b29) (neg2 b55) (neg2 b43) (neg2 b32)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b25 : ¬ v 25 := u4x0 h.g3.c353 (neg2 b39) (neg2 b27) (neg2 b41)
  have b56 : v 56 := u14x0 (d9484 v h) b25 b28 (neg2 b76) b62 (neg2 b39) (neg2 b75) (neg2 b29) (neg2 b55) (neg2 b42) (neg2 b32) b81 (neg2 b88) (neg2 b85)
  have b70 : ¬ v 70 := u4x3 h.g23.c4103 b46 (neg2 b56) b48
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  have b47 : v 47 := u4x1 h.g40.c7368 (neg2 b63) (neg2 b75) (neg2 b82)
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d9486 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 49 ∨ v 62 ∨ v 35 ∨ v 46 ∨ ¬ v 55 ∨ ¬ v 43 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b63 : ¬ v 63 := u4x2 h.g23.c4101 b46 (neg2 b56) b49
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b70 : v 70 := u5x4 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d9487 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 55 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u9x0 (d9485 v h) (neg2 b76) b62 (neg2 b55) (neg2 b43) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b34 : ¬ v 34 := u7x0 (d9483 v h) (neg2 b76) (neg2 b39) (neg2 b29) (neg2 b55) (neg2 b43) (neg2 b32)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b90 : ¬ v 90 := u4x3 h.g43.c7661 b27 (neg2 b76) b81
  have b56 : ¬ v 56 := u9x0 (d9486 v h) b49 b62 b35 b46 (neg2 b55) (neg2 b43) b36 (neg2 b85)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b40 : ¬ v 40 := u9x0 (d9470 v h) b56 (neg2 b76) b62 b35 (neg2 b39) (neg2 b75) (neg2 b55) (neg2 b32)
  have b70 : v 70 := u5x4 h.g14.c2932 (neg2 b88) b25 b56 b27
  have b47 : v 47 := u4x1 h.g42.c7560 (neg2 b70) (neg2 b75) b40
  have b33 : v 33 := u6x0 (d9471 v h) b91 b40 b90 (neg2 b75) (neg2 b55)
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d9488 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 55 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b76 : v 76 := u8x0 (d9482 v h) b62 (neg2 b55) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u7x0 (d9483 v h) (neg2 b76) (neg2 b39) (neg2 b29) (neg2 b55) (neg2 b43) (neg2 b32)
  have b41 : ¬ v 41 := u9x0 (d9487 v h) (neg2 b76) b62 (neg2 b55) (neg2 b43) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b70 : v 70 := u5x4 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b41
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b26 : v 26 := u4x0 h.g39.c7175 (neg2 b75) b81 (neg2 b89)
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  have b28 : v 28 := u4x0 h.g46.c8156 b35 b81 (neg2 b91)
  have b40 : ¬ v 40 := u4x1 h.g3.c356 (neg2 b26) (neg2 b28) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  exact u4x4 h.g42.c7560 (neg2 b70) b47 (neg2 b75) b40

theorem d9489 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u5x4 h.g21.c3775 (neg2 b76) b41 (neg2 b55) (neg2 b62)
  have b90 : ¬ v 90 := u4x3 h.g44.c7829 (neg2 b55) b41 (neg2 b76)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b40 : v 40 := u4x1 h.g40.c7342 (neg2 b62) (neg2 b75) b90
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d9490 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  exact u4x4 h.g40.c7344 (neg2 b62) b40 (neg2 b75) b47

theorem d9491 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b62 : v 62 := u7x0 (d9488 v h) (neg2 b55) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62)
  have b34 : ¬ v 34 := u7x0 (d9483 v h) (neg2 b76) (neg2 b39) (neg2 b29) (neg2 b55) (neg2 b43) (neg2 b32)
  have b41 : v 41 := u8x0 (d9489 v h) b34 (neg2 b76) (neg2 b62) (neg2 b39) (neg2 b75) (neg2 b55) (neg2 b32)
  have b33 : ¬ v 33 := u7x0 (d9490 v h) (neg2 b62) (neg2 b39) (neg2 b75) (neg2 b29) (neg2 b43) (neg2 b32)
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b47 : v 47 := u4x1 h.g42.c7563 (neg2 b70) b33 b84
  have b40 : v 40 := u6x2 (d9471 v h) b33 b91 b90 (neg2 b75) (neg2 b55)
  have b48 : v 48 := u4x1 h.g45.c8040 (neg2 b70) (neg2 b76) b84
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9496 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  exact u5x5 (d9326 v h) b48 b41 (neg2 b62) b36 (neg2 b85)

theorem d9497 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 41 ∨ v 83 ∨ v 84 ∨ v 34 ∨ v 35 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b54 : ¬ v 54 := u5x0 h.g43.c7801 b34 (neg2 b76) b41 b89
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  exact u5x5 h.g21.c3763 (neg2 b76) b41 b54 b61 b68

theorem d9498 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : ¬ v 55 := u6x0 (d9491 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u7x0 (d9496 v h) (neg2 b39) (neg2 b62) (neg2 b43) (neg2 b32) b36 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b70 : v 70 := u5x4 h.g22.c3838 (neg2 b85) b36 b40 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b74 : ¬ v 74 := u5x2 h.g38.c7067 (neg2 b70) b46 b84 (neg2 b88)
  have b22 : v 22 := u5x1 h.g13.c2659 (neg2 b78) b55 (neg2 b60) b69
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9499 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b34 : ¬ v 34 := u7x0 (d9496 v h) (neg2 b39) (neg2 b62) (neg2 b43) (neg2 b32) b36 (neg2 b85)
  have b33 : ¬ v 33 := u7x0 (d9498 v h) (neg2 b62) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b31 : v 31 := u4x0 h.g16.c3114 b33 b34 b35
  have b30 : v 30 := u4x0 h.g15.c3087 b33 b34 b35
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b37 : ¬ v 37 := u4x1 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b39)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d9500 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 83 ∨ v 34 ∨ v 84 ∨ v 35 ∨ ¬ v 39 ∨ ¬ v 29 ∨ v 62 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b31 : v 31 := u4x0 h.g16.c3114 b33 b34 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b30 : v 30 := u4x0 h.g15.c3087 b33 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b38 : ¬ v 38 := u4x1 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b37 : ¬ v 37 := u4x1 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b39)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d9501 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 40 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 29 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9502 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 39 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u6x0 (d9499 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d9491 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b83 : ¬ v 83 := u5x0 h.g17.c3279 b34 b55 b62 b35
  have b33 : v 33 := u11x0 (d9500 v h) b83 b34 b84 b35 (neg2 b39) (neg2 b29) b62 (neg2 b43) (neg2 b32) b36
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g36.c6716 b4 (neg2 b74) b83 (neg2 b88)
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d9503 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 48 ∨ v 41 ∨ ¬ v 39 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  exact u5x5 h.g22.c3841 (neg2 b85) b36 b40 b41 b70

theorem d9505 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : v 27 := u4x0 h.g42.c7653 b74 b81 b48
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27) (neg2 b34)

theorem d9506 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9499 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d9491 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u5x0 (d9450 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b34 : v 34 := u7x0 (d9502 v h) (neg2 b39) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  have b33 : ¬ v 33 := u9x0 (d9503 v h) b48 b41 (neg2 b39) (neg2 b29) (neg2 b43) (neg2 b32) b36 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b74 : v 74 := u6x0 (d9505 v h) b48 (neg2 b34) (neg2 b29) b81 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g38.c7067 b46 (neg2 b74) b84 (neg2 b88)
  have b56 : ¬ v 56 := u5x0 h.g36.c6689 b46 (neg2 b74) b82 (neg2 b88)
  exact u5x5 h.g21.c3823 (neg2 b85) b36 b56 b41 b70

theorem d9507 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 74 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  exact u6x6 (d9505 v h) b74 b48 (neg2 b34) (neg2 b29) b81 (neg2 b85)

theorem d9508 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 34 ∨ ¬ v 15 ∨ v 69 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 62 ∨ v 55 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b20 : ¬ v 20 := u4x2 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b27)
  have b80 : v 80 := u4x2 h.g42.c7644 b20 b34 b48
  have b17 : v 17 := u5x1 h.g11.c2068 (neg2 b80) b55 b20 b69
  have b31 : v 31 := u5x1 h.g16.c3196 (neg2 b80) b55 b62 b69
  exact u4x4 h.g2.c254 (neg2 b15) (neg2 b29) (neg2 b17) (neg2 b31)

theorem d9509 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 22 ∨ v 74 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b24 : ¬ v 24 := u4x2 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b31)
  exact u4x4 h.g33.c5844 b24 b74 b81 b45

theorem d9510 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b43 : v 43 := u6x0 (d9477 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d9491 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9499 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b39 : ¬ v 39 := u6x0 (d9506 v h) (neg2 b78) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6452 b4 b39 (neg2 b88)
  have b71 : v 71 := u4x1 h.g34.c6443 b4 b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4535 (neg2 b71) b36 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4508 (neg2 b71) b36 (neg2 b85)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b73 : v 73 := u4x1 h.g35.c6497 b18 b39 (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9507 v h) b74 (neg2 b29) (neg2 b43) b81 (neg2 b85)
  have b48 : v 48 := u9x0 (d9508 v h) b34 (neg2 b15) b69 (neg2 b22) (neg2 b29) b62 b55 b81
  have b20 : ¬ v 20 := u4x2 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b48)
  have b31 : ¬ v 31 := u6x0 (d9509 v h) (neg2 b22) b74 (neg2 b29) (neg2 b43) b81
  have b80 : ¬ v 80 := u5x0 h.g16.c3196 b31 b55 b62 b69
  have b87 : v 87 := u4x3 h.g42.c7642 b20 b34 b80
  have b24 : v 24 := u4x0 h.g33.c5852 (neg2 b73) b81 (neg2 b87)
  have b10 : ¬ v 10 := u4x2 h.g1.c149 (neg2 b8) (neg2 b22) (neg2 b24)
  have b79 : v 79 := u4x2 h.g33.c5834 b10 b31 (neg2 b87)
  have b30 : v 30 := u5x1 h.g16.c3175 (neg2 b79) b55 b34 b69
  have b44 : v 44 := u5x1 h.g25.c4330 (neg2 b79) b55 b62 b69
  exact u4x4 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30) (neg2 b44)

theorem d9511 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b64 : ¬ v 64 := u5x0 h.g30.c4967 b1 (neg2 b71) b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4589 b1 (neg2 b71) b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4778 b1 (neg2 b71) b36 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d9512 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 1 ∨ v 18 ∨ ¬ v 29 ∨ ¬ v 15 ∨ v 69 ∨ v 55 ∨ v 62 ∨ v 74 ∨ v 78 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9507 v h) b74 (neg2 b29) (neg2 b43) b81 (neg2 b85)
  have b31 : ¬ v 31 := u6x0 (d9509 v h) (neg2 b22) b74 (neg2 b29) (neg2 b43) b81
  have b48 : v 48 := u9x0 (d9508 v h) b34 (neg2 b15) b69 (neg2 b22) (neg2 b29) b62 b55 b81
  have b80 : ¬ v 80 := u5x0 h.g16.c3196 b31 b55 b62 b69
  have b20 : ¬ v 20 := u4x2 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b48)
  have b87 : v 87 := u4x3 h.g42.c7642 b20 b34 b80
  have b73 : v 73 := u4x1 h.g35.c6491 b18 b80 (neg2 b88)
  have b24 : v 24 := u4x0 h.g33.c5852 (neg2 b73) b81 (neg2 b87)
  have b3 : v 3 := u4x0 h.g33.c5798 (neg2 b73) b78 (neg2 b87)
  exact u4x4 h.g0.c44 (neg2 b1) (neg2 b22) (neg2 b3) (neg2 b24)

theorem d9513 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 71 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u5x0 h.g31.c5129 b43 (neg2 b71) b36 (neg2 b85)
  have b56 : ¬ v 56 := u5x0 h.g28.c4751 b43 (neg2 b71) b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4940 b43 (neg2 b71) b36 (neg2 b85)
  exact u5x5 h.g21.c3817 (neg2 b85) b36 b56 b63 b70

theorem d9514 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b78 : ¬ v 78 := u5x0 (d9510 v h) (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g34.c6446 b4 b78 (neg2 b88)
  have b71 : v 71 := u4x1 h.g34.c6437 b4 b78 (neg2 b88)
  have b62 : ¬ v 62 := u4x0 h.g30.c4913 b36 (neg2 b71) (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4535 (neg2 b71) b36 (neg2 b85)
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b1 : v 1 := u4x0 (d9511 v h) (neg2 b71) b36 (neg2 b85)
  have b43 : ¬ v 43 := u13x0 (d9512 v h) (neg2 b1) b18 (neg2 b29) (neg2 b15) b69 b55 b62 b74 b78 b81 (neg2 b88) (neg2 b85)
  exact u4x4 (d9513 v h) b43 (neg2 b71) (neg2 b85) b36

theorem d9516 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 8 ∨ v 69 ∨ v 55 ∨ v 62 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : v 9 := u5x1 h.g9.c1387 (neg2 b79) b55 b62 b69
  have b23 : v 23 := u5x1 h.g13.c2683 (neg2 b79) b55 b62 b69
  exact u4x4 h.g1.c148 (neg2 b8) (neg2 b22) (neg2 b9) (neg2 b23)

theorem d9517 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : ¬ v 32 := u4x0 (d9514 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4556 (neg2 b71) b81 (neg2 b85)
  have b62 : ¬ v 62 := u4x0 h.g30.c4913 b36 (neg2 b71) (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4535 (neg2 b71) b36 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4508 (neg2 b71) b36 (neg2 b85)
  have b43 : v 43 := u4x0 (d9513 v h) (neg2 b71) (neg2 b85) b36
  have b29 : v 29 := u5x0 (d9401 v h) b62 b36 (neg2 b88) (neg2 b85)
  have b79 : ¬ v 79 := u6x0 (d9516 v h) (neg2 b8) b69 b55 b62 (neg2 b22)
  have b11 : v 11 := u4x0 h.g35.c6482 b32 b79 (neg2 b88)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b11)
  have b80 : v 80 := u4x2 h.g35.c6509 b18 b32 (neg2 b88)
  have b31 : v 31 := u5x1 h.g16.c3196 (neg2 b80) b55 b62 b69
  have b45 : v 45 := u5x1 h.g25.c4357 (neg2 b80) b55 b62 b69
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d9520 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 77 ∨ ¬ v 29 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  exact u4x4 h.g46.c8148 b28 (neg2 b77) b81 b49

theorem d9531 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 79 ∨ ¬ v 8 ∨ ¬ v 22 ∨ v 55 ∨ ¬ v 29 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u4x3 h.g1.c148 (neg2 b8) (neg2 b22) (neg2 b9)
  have b30 : ¬ v 30 := u4x3 h.g1.c169 (neg2 b8) (neg2 b29) (neg2 b9)
  have b28 : v 28 := u5x4 h.g13.c2685 (neg2 b79) b23 b55 b62
  have b35 : v 35 := u5x4 h.g16.c3171 (neg2 b79) b30 b55 b62
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9532 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 8 ∨ v 62 ∨ ¬ v 22 ∨ v 55 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u7x0 (d9531 v h) (neg2 b79) (neg2 b8) (neg2 b22) b55 (neg2 b29) b62
  have b14 : v 14 := u5x4 h.g9.c1389 (neg2 b79) b9 b55 b62
  have b35 : ¬ v 35 := u4x3 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14)
  have b28 : ¬ v 28 := u4x3 h.g1.c153 (neg2 b8) (neg2 b22) (neg2 b14)
  have b30 : v 30 := u5x1 h.g16.c3171 (neg2 b79) b55 b62 b35
  have b23 : v 23 := u5x1 h.g13.c2685 (neg2 b79) b55 b62 b28
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b29) (neg2 b23) (neg2 b30)

theorem d9534 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 5 ∨ ¬ v 7 ∨ v 64 ∨ ¬ v 14 ∨ v 8 ∨ ¬ v 77 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u4x0 (d9517 v h) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u4x0 (d9514 v h) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b50 : v 50 := u4x1 h.g8.c1096 b8 b13 b64
  have b12 : v 12 := u4x1 h.g8.c1114 b8 b13 b64
  have b82 : v 82 := u5x3 h.g35.c6536 (neg2 b50) b4 b32 (neg2 b88)
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b49 : ¬ v 49 := u4x3 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b14)
  have b42 : v 42 := u5x1 (d9286 v h) b49 (neg2 b77) b36 (neg2 b85)
  have b40 : ¬ v 40 := u4x1 h.g1.c209 (neg2 b12) (neg2 b14) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  exact u4x4 h.g19.c3544 b36 b40 b41 b64

theorem d9538 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : ¬ v 81 := u5x0 h.g14.c2763 b25 b26 b27 b28
  have b88 : ¬ v 88 := u5x0 h.g14.c2952 b25 b26 b27 b28
  have b74 : ¬ v 74 := u5x0 h.g13.c2574 b25 b26 b27 b28
  exact u4x4 h.g46.c8137 b28 b74 b81 b88

theorem d9539 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  exact u4x4 (d9538 v h) b27 b28 b26 b25

theorem d9540 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  exact u4x4 h.g15.c3060 b29 b33 b34 b35

theorem d9542 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 32 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  exact u4x4 h.g16.c3141 b32 b33 b34 b35

theorem d9544 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  exact u4x4 h.g19.c3546 b36 b40 b41 b42

theorem d9545 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 39 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  exact u4x4 h.g20.c3627 b39 b40 b41 b42

theorem d9546 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : ¬ v 22 := u6x0 (d9539 v h) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u6x0 (d9540 v h) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u6x0 (d9542 v h) b32 (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b39 : ¬ v 39 := u6x0 (d9544 v h) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u6x0 (d9545 v h) b39 (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b43 : v 43 := u4x3 h.g27.c4572 b22 b29 b36
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  exact u4x4 h.g24.c4113 b46 b47 b48 b49

theorem d9547 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 12 ∨ v 14 ∨ v 41 ∨ v 40 ∨ v 39 ∨ ¬ v 81 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b60 : v 60 := u4x2 h.g9.c1164 b11 b12 b14
  have b46 : v 46 := u4x3 h.g35.c6489 b11 b32 b39
  have b62 : v 62 := u5x3 h.g9.c1459 (neg2 b81) b11 b12 b69
  have b26 : v 26 := u4x1 h.g12.c2408 b22 (neg2 b60) (neg2 b67)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  exact u4x4 h.g43.c7668 b27 (neg2 b76) b41 b48

theorem d9548 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 14 ∨ v 41 ∨ v 40 ∨ v 39 ∨ ¬ v 81 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b11 : v 11 := u12x0 (d9547 v h) b12 b14 b41 b40 b39 (neg2 b81) b22 b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b8 : ¬ v 8 := u4x1 h.g0.c3 (neg2 b1) (neg2 b4) (neg2 b11)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  exact u4x4 h.g8.c1116 b8 b12 b13 b14

theorem d9549 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 41 ∨ v 40 ∨ v 39 ∨ ¬ v 81 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b7 : ¬ v 7 := u5x0 (d9546 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b12 : v 12 := u12x0 (d9548 v h) b14 b41 b40 b39 (neg2 b81) b22 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b4) (neg2 b5) (neg2 b12)
  have b8 : ¬ v 8 := u4x1 h.g0.c4 (neg2 b1) (neg2 b5) (neg2 b12)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b53 : v 53 := u4x1 h.g8.c1152 b11 b13 b14
  have b46 : v 46 := u4x3 h.g35.c6489 b11 b32 b39
  have b55 : v 55 := u5x2 h.g9.c1447 (neg2 b81) b11 b13 b69
  have b50 : v 50 := u4x1 h.g8.c1098 b8 b13 b14
  have b57 : v 57 := u4x2 h.g12.c2396 b22 (neg2 b53) (neg2 b67)
  have b27 : v 27 := u4x2 h.g12.c2402 b22 (neg2 b53) (neg2 b67)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b84 : ¬ v 84 := u5x0 h.g7.c886 b7 (neg2 b50) (neg2 b57) b69
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  exact u5x5 h.g41.c7473 (neg2 b67) b26 (neg2 b75) b84 b47

theorem d9550 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 12 ∨ v 41 ∨ v 40 ∨ v 39 ∨ ¬ v 81 ∨ v 29 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b46 : v 46 := u4x3 h.g35.c6489 b11 b32 b39
  have b62 : v 62 := u5x3 h.g9.c1459 (neg2 b81) b11 b12 b69
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  exact u5x5 h.g22.c3970 (neg2 b90) b41 b40 b63 b70

theorem d9551 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 8 ∨ ¬ v 14 ∨ v 41 ∨ v 40 ∨ v 39 ∨ v 78 ∨ ¬ v 81 ∨ v 29 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b42 : v 42 := u4x3 h.g20.c3627 b39 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b7 : ¬ v 7 := u5x0 (d9546 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b11 : v 11 := u12x0 (d9550 v h) b12 b41 b40 b39 (neg2 b81) b29 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b65 : ¬ v 65 := u4x3 h.g8.c1115 b8 b12 b13
  have b37 : v 37 := u4x0 h.g19.c3571 b40 b41 b65
  have b9 : ¬ v 9 := u4x0 h.g1.c200 (neg2 b37) (neg2 b14) (neg2 b42)
  have b79 : ¬ v 79 := u5x0 h.g9.c1411 b9 b12 b13 b69
  have b85 : ¬ v 85 := u4x3 h.g27.c4511 b8 b29 b79
  have b86 : v 86 := u4x3 h.g27.c4510 b8 b29 b79
  have b43 : v 43 := u4x3 h.g27.c4512 b8 b29 b79
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b70 : v 70 := u5x4 h.g9.c1600 (neg2 b86) b9 b12 b13
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d9552 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 29 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b36 : v 36 := u4x2 h.g27.c4570 b22 b29 b88
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b42 : v 42 := u4x3 h.g20.c3627 b39 b40 b41
  have b14 : v 14 := u11x0 (d9549 v h) b41 b40 b39 (neg2 b81) b22 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b8 : ¬ v 8 := u4x0 h.g1.c195 (neg2 b36) (neg2 b14) (neg2 b42)
  have b12 : v 12 := u14x0 (d9551 v h) b8 (neg2 b14) b41 b40 b39 b78 (neg2 b81) b29 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b4) (neg2 b5) (neg2 b12)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b46 : v 46 := u4x3 h.g35.c6489 b11 b32 b39
  have b55 : v 55 := u5x2 h.g9.c1447 (neg2 b81) b11 b13 b69
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  exact u4x4 h.g22.c3949 (neg2 b89) b40 b41 b70

theorem d9553 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 29 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : v 88 := u8x0 (d9552 v h) b29 b22 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b7 : ¬ v 7 := u5x0 (d9546 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b11 : v 11 := u4x0 h.g35.c6488 b32 b39 (neg2 b88)
  have b62 : ¬ v 62 := u4x0 h.g37.c6866 b39 b32 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6650 b32 b39 (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6839 b32 b39 (neg2 b88)
  have b55 : ¬ v 55 := u4x0 h.g36.c6677 b39 b32 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g38.c7055 b39 b32 (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7028 b32 b39 (neg2 b88)
  have b8 : ¬ v 8 := u4x1 h.g0.c3 (neg2 b1) (neg2 b4) (neg2 b11)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b71 : ¬ v 71 := u5x0 h.g9.c1177 b8 b54 b13 b68
  have b74 : ¬ v 74 := u5x0 h.g20.c3727 b39 b40 b61 b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b81 : ¬ v 81 := u5x0 h.g16.c3223 b32 b55 b62 b69
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9554 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 48 ∨ v 47 ∨ v 46 ∨ v 36 ∨ ¬ v 88 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b4) (neg2 b6) (neg2 b13)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b39 : v 39 := u4x2 h.g35.c6489 b11 b32 b46
  have b63 : v 63 := u5x3 h.g10.c1648 (neg2 b88) b11 b12 b70
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b83 : v 83 := u5x3 h.g37.c6887 (neg2 b63) b46 b32 (neg2 b88)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  exact u5x5 h.g44.c7825 (neg2 b55) b41 (neg2 b76) (neg2 b83) b89

theorem d9555 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 40 ∨ v 13 ∨ v 48 ∨ v 47 ∨ v 46 ∨ ¬ v 88 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  have b39 : v 39 := u4x2 h.g35.c6489 b11 b32 b46
  have b56 : v 56 := u5x2 h.g10.c1636 (neg2 b88) b11 b13 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b34 : v 34 := u4x2 h.g44.c7866 (neg2 b56) b48 b41
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  have b69 : ¬ v 69 := u4x3 h.g21.c3761 (neg2 b75) b40 b41
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  exact u4x4 h.g17.c3268 (neg2 b82) b33 b62 b69

theorem d9556 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 48 ∨ v 47 ∨ v 46 ∨ v 36 ∨ ¬ v 88 ∨ v 29 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : ¬ v 13 := u10x0 (d9554 v h) b48 b47 b46 b36 (neg2 b88) b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b49 : v 49 := u4x3 h.g24.c4113 b46 b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  have b11 : v 11 := u11x0 (d9555 v h) b40 b13 b48 b47 b46 (neg2 b88) b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b8 : ¬ v 8 := u4x1 h.g0.c3 (neg2 b1) (neg2 b4) (neg2 b11)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5)
  have b86 : v 86 := u4x3 h.g27.c4516 b8 b29 b36
  have b89 : ¬ v 89 := u4x0 h.g10.c1681 b12 b13 b70
  have b14 : v 14 := u4x3 h.g8.c1116 b8 b12 b13
  have b65 : ¬ v 65 := u4x3 h.g8.c1115 b8 b12 b13
  have b75 : ¬ v 75 := u4x1 h.g38.c7128 b12 b40 b47
  have b9 : v 9 := u5x1 h.g9.c1600 (neg2 b86) b12 b13 b70
  have b51 : ¬ v 51 := u5x0 h.g28.c4606 b8 b75 b36 b89
  have b44 : v 44 := u4x0 h.g23.c4039 b51 b48 b65
  exact u4x4 h.g1.c221 (neg2 b9) (neg2 b44) (neg2 b14) (neg2 b49)

theorem d9557 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 22 ∨ ¬ v 1 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u8x0 (d9552 v h) b29 b22 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u8x0 (d9553 v h) b29 b22 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : v 43 := u4x3 h.g27.c4572 b22 b29 b36
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  have b40 : v 40 := u12x0 (d9556 v h) b48 b47 b46 b36 (neg2 b88) b29 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b56 : v 56 := u5x2 h.g22.c3904 (neg2 b88) b39 b41 b70
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d9558 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  exact u4x4 h.g20.c3627 b39 b40 b41 b42

theorem d9559 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 74 ∨ v 88 ∨ v 34 ∨ v 33 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b81 : v 81 := u4x2 h.g43.c7669 b27 b34 b88
  have b54 : v 54 := u5x2 h.g13.c2555 (neg2 b74) b25 b27 (neg2 b67)
  have b89 : v 89 := u5x4 h.g35.c6637 (neg2 b54) b32 (neg2 b74) (neg2 b81)
  have b69 : v 69 := u5x4 h.g16.c3247 (neg2 b81) b32 b33 b34
  exact u4x4 h.g41.c7541 (neg2 b69) b40 b33 (neg2 b89)

theorem d9560 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 36 ∨ v 34 ∨ v 33 ∨ v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b40 : v 40 := u9x0 (d9559 v h) (neg2 b74) b88 b34 b33 b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b54 : v 54 := u5x2 h.g20.c3715 (neg2 b74) b39 b41 b68
  have b48 : v 48 := u4x3 h.g43.c7812 (neg2 b54) b34 b41
  have b46 : v 46 := u4x3 h.g36.c6651 (neg2 b54) b32 b39
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d9561 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 70 ∨ ¬ v 88 ∨ v 34 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b39 : v 39 := u5x3 h.g38.c7082 (neg2 b70) b46 b32 (neg2 b88)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d9562 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u5x0 (d9546 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b29 : v 29 := u7x0 (d9557 v h) b22 (neg2 b1) b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b35 : v 35 := u4x3 h.g16.c3141 b32 b33 b34
  have b36 : ¬ v 36 := u7x0 (d9558 v h) (neg2 b35) (neg2 b29) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : v 88 := u9x0 (d9560 v h) b36 b34 b33 b22 b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b70 : v 70 := u5x4 h.g18.c3436 (neg2 b88) b32 b33 b34
  have b47 : ¬ v 47 := u8x0 (d9561 v h) (neg2 b70) (neg2 b88) b34 b32 (neg2 b6) (neg2 b5) (neg2 b4)
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b54 : ¬ v 54 := u4x0 h.g35.c6644 b32 b82 (neg2 b88)
  exact u5x5 h.g20.c3634 (neg2 b71) b36 b54 b41 b68

theorem d9563 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 22 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : v 28 := u4x1 (d9538 v h) b27 b26 b25
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28)
  exact u4x4 h.g20.c3627 b39 b40 b41 b42

theorem d9564 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 40 ∨ v 29 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u6x0 (d9562 v h) b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u6x0 (d9563 v h) (neg2 b22) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b33 : v 33 := u4x1 h.g39.c7189 b26 b40 b88
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b68 : v 68 := u5x4 h.g13.c2572 (neg2 b74) b25 b26 b27
  have b81 : v 81 := u4x2 h.g43.c7669 b27 b34 b88
  have b43 : v 43 := u4x3 h.g31.c5085 (neg2 b68) b29 b36
  have b46 : v 46 := u5x4 h.g37.c7017 (neg2 b68) b32 (neg2 b74) (neg2 b81)
  exact u4x4 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4) (neg2 b46)

theorem d9565 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 29 ∨ v 36 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  exact u4x4 h.g24.c4112 b46 b47 b48 (neg2 b70)

theorem d9566 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u6x0 (d9562 v h) b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u6x0 (d9563 v h) (neg2 b22) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b70 : ¬ v 70 := u7x0 (d9565 v h) b29 b36 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 h.g15.c3004 b27 b26 b70
  have b89 : ¬ v 89 := u4x0 h.g14.c2977 b26 b27 b70
  have b88 : ¬ v 88 := u5x0 h.g14.c2950 b25 b26 b27 b70
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b40 : v 40 := u8x1 (d9564 v h) b88 b29 b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b74 : v 74 := u4x1 h.g43.c7657 b27 b41 b88
  have b68 : v 68 := u5x4 h.g20.c3715 (neg2 b74) b39 b54 b41
  have b60 : ¬ v 60 := u5x0 h.g36.c6811 b25 b32 b39 b90
  have b53 : ¬ v 53 := u5x0 h.g35.c6622 b25 b32 b39 b89
  exact u4x4 h.g16.c3116 b32 b53 b60 (neg2 b68)

theorem d9567 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 6 ∨ ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u6x0 (d9562 v h) b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : v 28 := u4x1 (d9538 v h) b27 b26 b25
  have b29 : v 29 := u6x0 (d9566 v h) b32 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  exact u4x4 h.g16.c3141 b32 b33 b34 b35

theorem d9568 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 41 ∨ v 40 ∨ v 34 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d9569 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u5x0 (d9567 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b88 : v 88 := u7x0 (d9568 v h) b41 b40 b34 b33 (neg2 b6) (neg2 b5)
  have b70 : v 70 := u5x4 h.g22.c3922 (neg2 b88) b39 b40 b41
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b48 : v 48 := u4x1 h.g45.c8055 (neg2 b70) b34 b41
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d9570 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u5x0 (d9546 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b32 : v 32 := u5x0 (d9567 v h) (neg2 b6) (neg2 b1) (neg2 b5) (neg2 b4)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b35 : v 35 := u4x3 h.g15.c3060 b29 b33 b34
  have b36 : ¬ v 36 := u5x0 (d9569 v h) (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b70 : ¬ v 70 := u7x0 (d9565 v h) b29 b36 (neg2 b6) (neg2 b5) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b85 : ¬ v 85 := u5x0 h.g18.c3355 b29 b33 b34 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b69 : v 69 := u5x4 h.g16.c3166 (neg2 b78) b29 b33 b34
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b46 : v 46 := u5x4 h.g37.c7032 (neg2 b69) b39 b77 b84
  exact u4x4 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4) (neg2 b46)

theorem d9572 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 7 ∨ v 41 ∨ ¬ v 81 ∨ v 78 ∨ v 22 ∨ v 25 ∨ v 40 ∨ v 39 ∨ v 33 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b55 : v 55 := u5x2 h.g13.c2738 (neg2 b81) b25 b62 (neg2 b67)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b75 : v 75 := u5x2 h.g36.c6652 (neg2 b55) b39 b82 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b91 : v 91 := u6x1 (d9471 v h) b33 b40 b90 (neg2 b75) (neg2 b55)
  have b71 : ¬ v 71 := u5x0 h.g12.c2468 b22 b54 b61 (neg2 b67)
  exact u4x4 h.g45.c8057 b7 b71 b78 (neg2 b91)

theorem d9573 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 88 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b42 : v 42 := u4x3 h.g20.c3627 b39 b40 b41
  have b7 : ¬ v 7 := u4x2 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b42)
  have b70 : v 70 := u11x0 (d9572 v h) b7 b41 (neg2 b81) b78 b22 b25 b40 b39 b33 b29
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b28 : v 28 := u4x0 h.g46.c8149 (neg2 b77) (neg2 b84) b88
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  exact u4x4 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28) (neg2 b49)

theorem d9574 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 70 ∨ v 78 ∨ v 33 ∨ v 29 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  exact u5x5 h.g18.c3355 (neg2 b85) b29 b33 b34 b70

theorem d9575 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 34 ∨ v 78 ∨ v 40 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34)
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b71 : ¬ v 71 := u5x0 h.g24.c4138 b43 b47 b48 b68
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d9576 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 46 ∨ ¬ v 81 ∨ v 40 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  exact u5x5 h.g26.c4402 (neg2 b81) b46 b47 b62 b69

theorem d9577 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 69 ∨ v 7 ∨ v 46 ∨ v 70 ∨ ¬ v 81 ∨ v 40 ∨ v 39 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u5x2 h.g26.c4399 (neg2 b81) b46 b48 b69
  have b55 : v 55 := u5x2 h.g26.c4390 (neg2 b81) b46 b48 b69
  have b90 : ¬ v 90 := u4x0 h.g8.c1044 b6 b56 b7
  have b91 : ¬ v 91 := u5x0 h.g8.c1069 b7 b56 b6 b70
  have b75 : v 75 := u5x2 h.g36.c6657 (neg2 b55) b39 (neg2 b81) b46
  exact u6x6 (d9471 v h) b33 b91 b40 b90 (neg2 b75) (neg2 b55)

theorem d9578 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 7 ∨ v 43 ∨ v 46 ∨ v 70 ∨ ¬ v 41 ∨ ¬ v 81 ∨ v 78 ∨ v 25 ∨ v 88 ∨ v 40 ∨ v 39 ∨ v 33 ∨ v 29 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b47 : v 47 := u5x0 (d9576 v h) b46 (neg2 b81) b40 b33
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b48 : v 48 := u10x0 (d9577 v h) b69 b7 b46 b70 (neg2 b81) b40 b39 b33 b6
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b55 : v 55 := u5x2 h.g13.c2743 (neg2 b81) b25 b27 b69
  have b74 : ¬ v 74 := u4x2 h.g36.c6669 (neg2 b55) b39 b46
  have b75 : v 75 := u5x2 h.g36.c6657 (neg2 b55) b39 (neg2 b81) b46
  have b83 : ¬ v 83 := u4x2 h.g42.c7654 b27 b74 b88
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b85 : ¬ v 85 := u5x0 h.g18.c3349 b29 b33 b63 b70
  have b42 : v 42 := u5x4 h.g21.c3747 (neg2 b75) b40 (neg2 b55) b61
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d9579 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 43 ∨ v 6 ∨ v 46 ∨ v 70 ∨ ¬ v 41 ∨ ¬ v 81 ∨ v 78 ∨ v 25 ∨ v 88 ∨ v 40 ∨ v 39 ∨ v 33 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u15x0 (d9578 v h) b7 b43 b46 b70 (neg2 b41) (neg2 b81) b78 b25 b88 b40 b39 b33 b29 b6
  have b77 : v 77 := u5x2 h.g38.c7035 (neg2 b69) b39 (neg2 b81) b46
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  exact u4x4 h.g45.c8066 b7 (neg2 b77) b78 (neg2 b91)

theorem d9580 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 88 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u7x0 (d9573 v h) b88 (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b46 : ¬ v 46 := u8x0 (d9575 v h) (neg2 b34) b78 b40 (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : v 47 := u5x0 (d9576 v h) b46 (neg2 b81) b40 b33
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b7 : v 7 := u14x0 (d9579 v h) b43 b6 b46 b70 (neg2 b41) (neg2 b81) b78 b25 b88 b40 b39 b33 b29
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  exact u4x4 h.g46.c8163 b28 b35 b42 b49

theorem d9581 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b70 : v 70 := u7x0 (d9580 v h) b88 (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b74 : ¬ v 74 := u4x2 h.g38.c7071 (neg2 b70) b46 (neg2 b81)
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b28 : v 28 := u4x0 h.g46.c8140 b74 (neg2 b84) b88
  have b7 : ¬ v 7 := u4x2 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b28)
  have b49 : ¬ v 49 := u4x3 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28)
  exact u4x4 h.g45.c8067 b7 (neg2 b77) b78 b49

theorem d9582 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 61 ∨ ¬ v 48 ∨ ¬ v 81 ∨ v 46 ∨ v 62 ∨ ¬ v 41 ∨ ¬ v 88 ∨ v 40 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u5x4 h.g26.c4395 (neg2 b81) b46 (neg2 b56) b62
  have b69 : v 69 := u5x4 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b77 : v 77 := u5x2 h.g38.c7034 (neg2 b69) b39 (neg2 b81) (neg2 b88)
  exact u5x5 h.g21.c3809 (neg2 b77) b42 b40 b61 (neg2 b69)

theorem d9583 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 22 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u6x0 (d9581 v h) (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b41 : v 41 := u5x3 h.g22.c3922 (neg2 b88) b39 b40 b70
  have b62 : ¬ v 62 := u5x3 h.g22.c3919 (neg2 b88) b39 b40 b70
  have b63 : v 63 := u5x3 h.g22.c3916 (neg2 b88) b39 b40 b70
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b76 : v 76 := u5x2 h.g37.c6875 (neg2 b63) b46 b39 (neg2 b88)
  have b78 : ¬ v 78 := u4x3 h.g30.c4947 (neg2 b63) b43 b29
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b85 : v 85 := u4x3 h.g42.c7582 b6 (neg2 b76) (neg2 b83)
  have b48 : v 48 := u4x3 h.g42.c7581 b6 (neg2 b76) b78
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b56 : ¬ v 56 := u10x0 (d9582 v h) b61 (neg2 b48) (neg2 b81) b46 b62 (neg2 b41) (neg2 b88) b40 b39
  have b60 : ¬ v 60 := u5x3 h.g14.c2848 (neg2 b85) b22 b56 b70
  have b27 : v 27 := u5x3 h.g14.c2851 (neg2 b85) b22 b56 b70
  have b67 : v 67 := u4x3 h.g20.c3619 b39 b40 b60
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b32) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  exact u5x5 h.g13.c2756 (neg2 b81) b25 b26 b62 (neg2 b67)

theorem d9584 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 81 ∨ v 78 ∨ ¬ v 84 ∨ ¬ v 77 ∨ ¬ v 88 ∨ v 40 ∨ v 39 ∨ v 33 ∨ v 29 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : v 85 := u4x3 h.g45.c8065 b7 (neg2 b77) b78
  have b91 : ¬ v 91 := u4x3 h.g45.c8066 b7 (neg2 b77) b78
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b75 : v 75 := u5x2 h.g36.c6656 (neg2 b55) b39 (neg2 b81) (neg2 b88)
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  exact u4x4 h.g17.c3268 (neg2 b82) b33 b62 b69

theorem d9585 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u6x0 (d9581 v h) (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b70 : v 70 := u7x0 (d9583 v h) b22 (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b77 : v 77 := u5x2 h.g38.c7064 (neg2 b70) b46 b39 (neg2 b88)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b7 : v 7 := u11x0 (d9584 v h) (neg2 b81) b78 (neg2 b84) (neg2 b77) (neg2 b88) b40 b39 b33 b29 b6
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  exact u4x4 h.g20.c3624 b39 b40 (neg2 b62) b42

theorem d9586 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 26 ∨ v 25 ∨ ¬ v 22 ∨ ¬ v 88 ∨ v 40 ∨ v 39 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u5x3 h.g22.c3922 (neg2 b88) b39 b40 b70
  have b27 : v 27 := u5x3 h.g14.c2950 (neg2 b88) b25 b26 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d9587 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 84 ∨ ¬ v 77 ∨ v 89 ∨ ¬ v 22 ∨ ¬ v 36 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b28)
  have b42 : ¬ v 42 := u4x3 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28)
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  exact u5x5 h.g47.c8311 (neg2 b55) b42 (neg2 b77) (neg2 b84) b89

theorem d9588 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b88 : v 88 := u6x0 (d9581 v h) (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u6x0 (d9585 v h) (neg2 b36) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u4x3 h.g39.c7190 b26 b33 b40
  have b47 : v 47 := u4x3 h.g39.c7191 b26 b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b70 : v 70 := u8x0 (d9586 v h) b26 b25 (neg2 b22) (neg2 b88) b40 b39 (neg2 b36)
  have b77 : v 77 := u5x2 h.g38.c7064 (neg2 b70) b46 b39 (neg2 b88)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b28 : ¬ v 28 := u8x0 (d9587 v h) (neg2 b84) (neg2 b77) b89 (neg2 b22) (neg2 b36) b6 (neg2 b1)
  have b91 : ¬ v 91 := u4x3 h.g46.c8150 b28 (neg2 b77) (neg2 b84)
  have b60 : ¬ v 60 := u5x3 h.g14.c2949 (neg2 b88) b25 b26 b28
  have b67 : ¬ v 67 := u5x0 h.g41.c7486 b26 b33 b40 b91
  exact u4x4 h.g20.c3619 b39 b40 b60 b67

theorem d9589 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 40 ∨ ¬ v 88 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b70 : ¬ v 70 := u4x0 h.g42.c7569 b47 b33 b40
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b19 : v 19 := u4x0 h.g39.c7164 b33 b40 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b18 : ¬ v 18 := u4x1 h.g0.c37 (neg2 b4) (neg2 b5) (neg2 b19)
  have b56 : ¬ v 56 := u5x0 h.g36.c6680 b46 b75 b82 (neg2 b88)
  exact u5x5 h.g12.c2278 (neg2 b88) b18 b56 b63 b70

theorem d9590 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 88 ∨ v 36 ∨ v 29 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u4x0 h.g27.c4545 b29 b36 b43
  have b56 : ¬ v 56 := u4x0 h.g29.c4761 b43 b29 b36
  have b63 : ¬ v 63 := u4x0 h.g30.c4950 b43 b29 b36
  have b70 : ¬ v 70 := u4x0 h.g31.c5139 b43 b29 b36
  have b18 : ¬ v 18 := u4x3 h.g0.c24 (neg2 b1) (neg2 b15) (neg2 b4)
  exact u5x5 h.g12.c2278 (neg2 b88) b18 b56 b63 b70

theorem d9591 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 74 ∨ v 53 ∨ v 27 ∨ ¬ v 41 ∨ v 25 ∨ v 39 ∨ v 47 ∨ v 46 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u5x0 h.g36.c6794 b25 b76 b39 (neg2 b88)
  have b62 : ¬ v 62 := u4x0 h.g37.c6849 b39 b76 b46
  have b42 : v 42 := u4x3 h.g20.c3603 b39 b53 b60
  have b49 : v 49 := u4x3 h.g24.c4107 b46 b47 b60
  have b69 : ¬ v 69 := u4x3 h.g20.c3602 b39 b53 b60
  have b81 : ¬ v 81 := u5x0 h.g26.c4402 b46 b47 b62 b69
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  exact u4x4 h.g42.c7653 b27 b74 b81 b48

theorem d9592 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 25 ∨ ¬ v 26 ∨ v 70 ∨ v 39 ∨ ¬ v 40 ∨ v 47 ∨ v 46 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 88 ∨ v 36 ∨ v 33 ∨ v 29 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b53 : ¬ v 53 := u5x2 h.g14.c2941 (neg2 b88) b25 b27 b70
  have b56 : v 56 := u5x2 h.g14.c2932 (neg2 b88) b25 b27 b70
  have b74 : ¬ v 74 := u5x2 h.g36.c6695 (neg2 b56) b46 b39 (neg2 b88)
  have b75 : v 75 := u5x2 h.g36.c6686 (neg2 b56) b46 b39 (neg2 b88)
  have b76 : v 76 := u10x0 (d9591 v h) b74 b53 b27 (neg2 b41) b25 b39 b47 b46 (neg2 b88)
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b63 : ¬ v 63 := u4x0 h.g40.c7365 b47 (neg2 b75) b83
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b49 : v 49 := u5x4 h.g24.c4233 (neg2 b75) b47 (neg2 b56) b61
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : ¬ v 7 := u4x2 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b49)
  exact u4x4 h.g5.c666 (neg2 b76) b6 b54 b7

theorem d9593 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 70 ∨ v 22 ∨ ¬ v 88 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b40 : v 40 := u7x1 (d9589 v h) (neg2 b43) (neg2 b88) b33 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b41 : ¬ v 41 := u16x0 (d9592 v h) b25 (neg2 b26) b70 b39 (neg2 b40) b47 b46 (neg2 b43) b85 (neg2 b88) b36 b33 b29 b6 (neg2 b1)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b55 : ¬ v 55 := u5x2 h.g22.c3913 (neg2 b88) b39 b41 b70
  have b56 : v 56 := u5x2 h.g22.c3904 (neg2 b88) b39 b41 b70
  have b60 : ¬ v 60 := u5x0 h.g36.c6794 b25 b76 b39 (neg2 b88)
  have b62 : ¬ v 62 := u4x0 h.g37.c6849 b39 b76 b46
  have b67 : v 67 := u4x3 h.g23.c4096 b46 (neg2 b56) b60
  have b49 : v 49 := u4x3 h.g24.c4107 b46 b47 b60
  have b91 : v 91 := u5x4 h.g30.c5056 (neg2 b67) b22 b29 b36
  have b78 : ¬ v 78 := u5x0 h.g13.c2657 b22 b55 b62 (neg2 b67)
  have b77 : v 77 := u5x2 h.g37.c6984 (neg2 b67) b25 b39 b46
  have b7 : ¬ v 7 := u4x2 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b49)
  exact u4x4 h.g45.c8066 b7 (neg2 b77) b78 (neg2 b91)

theorem d9594 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 39 ∨ v 47 ∨ v 46 ∨ v 85 ∨ ¬ v 88 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b76 : v 76 := u5x2 h.g37.c6875 (neg2 b63) b46 b39 (neg2 b88)
  exact u4x4 h.g42.c7582 b6 (neg2 b76) (neg2 b83) b85

theorem d9596 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 54 ∨ ¬ v 75 ∨ v 55 ∨ v 26 ∨ v 47 ∨ v 46 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b67 : ¬ v 67 := u5x0 h.g41.c7464 b26 b77 b84 b47
  have b60 : ¬ v 60 := u5x0 h.g39.c7284 b26 (neg2 b75) b83 b47
  exact u4x4 h.g23.c4105 b46 b47 b60 b67

theorem d9597 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 22 ∨ ¬ v 88 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b40 : v 40 := u7x1 (d9589 v h) (neg2 b43) (neg2 b88) b33 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b63 : ¬ v 63 := u8x0 (d9594 v h) b39 b47 b46 b85 (neg2 b88) b33 b6
  have b26 : ¬ v 26 := u8x0 (d9593 v h) b70 b22 (neg2 b88) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b56 : v 56 := u5x2 h.g22.c3898 (neg2 b88) b39 b63 b70
  have b25 : v 25 := u5x1 h.g14.c2944 (neg2 b88) b26 b63 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b55 : ¬ v 55 := u5x2 h.g22.c3907 (neg2 b88) b39 b63 b70
  have b75 : v 75 := u5x2 h.g36.c6686 (neg2 b56) b46 b39 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : v 7 := u8x0 (d9596 v h) b54 (neg2 b75) b55 b26 b47 b46 b6
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c60 (neg2 b4) (neg2 b25) (neg2 b7)
  exact u4x4 h.g46.c8163 b28 b35 b42 b49

theorem d9598 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 88 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b40 : v 40 := u7x1 (d9589 v h) (neg2 b43) (neg2 b88) b33 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b77 : v 77 := u5x2 h.g38.c7064 (neg2 b70) b46 b39 (neg2 b88)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b7 : v 7 := u4x0 h.g45.c8068 (neg2 b77) (neg2 b84) b85
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  exact u4x4 h.g48.c8505 (neg2 b62) b42 (neg2 b77) b49

theorem d9599 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b40 : v 40 := u7x1 (d9589 v h) (neg2 b43) (neg2 b88) b33 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b63 : ¬ v 63 := u8x0 (d9594 v h) b39 b47 b46 b85 (neg2 b88) b33 b6
  have b70 : ¬ v 70 := u6x0 (d9598 v h) (neg2 b88) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u7x1 (d9597 v h) b70 (neg2 b88) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u5x5 h.g14.c2944 (neg2 b88) b25 b26 b63 b70

theorem d9600 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 7 ∨ v 47 ∨ v 46 ∨ v 26 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b67 : ¬ v 67 := u5x0 h.g41.c7482 b26 b33 b84 b47
  have b60 : ¬ v 60 := u5x0 h.g40.c7293 b26 b33 b83 b47
  exact u4x4 h.g23.c4105 b46 b47 b60 b67

theorem d9601 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 47 ∨ v 46 ∨ v 70 ∨ v 39 ∨ ¬ v 81 ∨ v 82 ∨ v 26 ∨ v 36 ∨ v 33 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : v 89 := u5x4 h.g28.c4726 (neg2 b55) b36 b29 b82
  have b75 : v 75 := u5x2 h.g36.c6657 (neg2 b55) b39 (neg2 b81) b46
  have b63 : v 63 := u4x2 h.g14.c2971 (neg2 b89) b26 b70
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b67 : v 67 := u4x3 h.g24.c4108 b46 b47 (neg2 b63)
  exact u4x4 h.g13.c2594 (neg2 b75) b26 b61 (neg2 b67)

theorem d9602 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : ¬ v 88 := u5x0 (d9599 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b40 : v 40 := u4x2 h.g39.c7189 b26 b33 b88
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d9603 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 46 ∨ v 70 ∨ v 7 ∨ v 39 ∨ ¬ v 81 ∨ v 82 ∨ v 26 ∨ v 36 ∨ v 33 ∨ v 29 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b55 : ¬ v 55 := u11x0 (d9601 v h) b47 b46 b70 b39 (neg2 b81) b82 b26 b36 b33 b29
  exact u7x7 (d9600 v h) b55 b7 b47 b46 b26 b33 b6

theorem d9604 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 81 ∨ v 26 ∨ v 25 ∨ v 36 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  exact u5x5 h.g13.c2755 (neg2 b81) b25 b26 b62 b69

theorem d9605 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 47 ∨ v 6 ∨ v 7 ∨ v 39 ∨ ¬ v 81 ∨ v 82 ∨ v 26 ∨ v 36 ∨ v 33 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u12x2 (d9603 v h) b47 b46 b7 b39 (neg2 b81) b82 b26 b36 b33 b29 b6
  have b55 : v 55 := u7x0 (d9600 v h) b7 b47 b46 b26 b33 b6
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b85 : ¬ v 85 := u4x3 h.g28.c4733 (neg2 b55) b36 b29
  exact u4x4 h.g45.c8068 b7 (neg2 b77) (neg2 b84) b85

theorem d9606 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b36 : ¬ v 36 := u5x0 (d9588 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x0 (d9599 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b40 : v 40 := u4x2 h.g39.c7189 b26 b33 b88
  have b82 : ¬ v 82 := u4x2 h.g39.c7186 b26 b33 b88
  have b81 : v 81 := u4x2 h.g39.c7183 b26 b33 b88
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b7 : ¬ v 7 := u5x0 (d9602 v h) (neg2 b32) (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : v 43 := u6x0 (d9604 v h) (neg2 b81) b26 b25 b36 b29
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  exact u11x11 (d9605 v h) b46 b47 b6 b7 b39 (neg2 b81) b82 b26 b36 b33 b29

theorem d9607 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 33 ∨ v 85 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b40 : v 40 := u7x1 (d9589 v h) (neg2 b43) (neg2 b88) b33 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b63 : ¬ v 63 := u8x0 (d9594 v h) b39 b47 b46 b85 (neg2 b88) b33 b6
  have b70 : ¬ v 70 := u5x0 h.g38.c7082 b46 b32 b39 (neg2 b88)
  exact u5x5 h.g18.c3430 (neg2 b88) b32 b33 b63 b70

theorem d9608 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 43 ∨ v 33 ∨ ¬ v 88 ∨ v 36 ∨ v 32 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g30.c4941 (neg2 b63) b43 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b46 : v 46 := u5x1 h.g37.c6887 (neg2 b63) b32 b83 (neg2 b88)
  have b47 : v 47 := u4x1 h.g40.c7374 (neg2 b63) b33 b83
  exact u4x4 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5) (neg2 b47)

theorem d9609 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 88 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b43 : ¬ v 43 := u7x0 (d9607 v h) b33 b85 (neg2 b88) (neg2 b5) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u6x3 (d9590 v h) b43 (neg2 b88) b36 (neg2 b4) (neg2 b1)
  have b63 : ¬ v 63 := u9x0 (d9608 v h) b43 b33 (neg2 b88) b36 b32 b6 (neg2 b5) (neg2 b4)
  have b70 : v 70 := u5x4 h.g18.c3430 (neg2 b88) b32 b33 b63
  have b35 : v 35 := u5x4 h.g18.c3432 (neg2 b88) b32 b33 b63
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b48 : v 48 := u4x2 h.g23.c4013 b43 b50 (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u5x5 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b83 b49

theorem d9610 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 70 ∨ v 46 ∨ ¬ v 88 ∨ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b56 : ¬ v 56 := u4x0 h.g36.c6705 b46 b32 b39
  have b63 : ¬ v 63 := u5x0 h.g37.c6893 b46 b32 b39 (neg2 b88)
  exact u5x5 h.g18.c3412 (neg2 b88) b32 b56 b63 b70

theorem d9611 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 7 ∨ v 40 ∨ v 70 ∨ v 47 ∨ v 46 ∨ ¬ v 88 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : v 56 := u5x2 h.g18.c3412 (neg2 b88) b32 b63 b70
  have b54 : ¬ v 54 := u5x2 h.g18.c3421 (neg2 b88) b32 b63 b70
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b69 : ¬ v 69 := u5x0 h.g41.c7521 b40 b77 (neg2 b82) b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  exact u5x5 h.g26.c4420 (neg2 b82) b47 (neg2 b56) b62 b69

theorem d9612 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 40 ∨ v 47 ∨ v 46 ∨ v 85 ∨ ¬ v 88 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : v 83 := u5x3 h.g37.c6887 (neg2 b63) b46 b32 (neg2 b88)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  exact u4x4 h.g42.c7582 b6 (neg2 b76) (neg2 b83) b85

theorem d9613 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 43 ∨ ¬ v 33 ∨ v 85 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b39 : v 39 := u5x0 (d9610 v h) b70 b46 (neg2 b88) b32
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b63 : ¬ v 63 := u8x0 (d9612 v h) b40 b47 b46 b85 (neg2 b88) b32 b6
  have b56 : v 56 := u5x2 h.g18.c3412 (neg2 b88) b32 b63 b70
  have b7 : v 7 := u9x1 (d9611 v h) b63 b40 b70 b47 b46 (neg2 b88) b32 b6
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  exact u4x4 h.g48.c8352 (neg2 b56) b49 b35 b42

theorem d9614 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b33 : v 33 := u6x0 (d9609 v h) (neg2 b88) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c67 (neg2 b1) (neg2 b5) (neg2 b33)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b70 : v 70 := u8x0 (d9613 v h) (neg2 b43) (neg2 b33) b85 (neg2 b88) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u5x3 h.g38.c7082 (neg2 b70) b46 b32 (neg2 b88)
  have b84 : v 84 := u5x3 h.g38.c7076 (neg2 b70) b46 b32 (neg2 b88)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b7 : v 7 := u4x0 h.g45.c8068 (neg2 b77) (neg2 b84) b85
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  exact u5x5 h.g47.c8313 (neg2 b55) b42 (neg2 b77) (neg2 b84) b49

theorem d9615 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 46 ∨ v 32 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b67 : ¬ v 67 := u5x0 h.g37.c7002 b25 b32 b39 b46
  have b60 : ¬ v 60 := u5x0 h.g36.c6813 b25 b32 b39 b46
  have b53 : ¬ v 53 := u5x0 h.g35.c6624 b25 b32 b39 b46
  exact u4x4 h.g20.c3601 b39 b53 b60 b67

theorem d9616 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ ¬ v 74 ∨ v 46 ∨ v 26 ∨ v 25 ∨ v 29 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b61 : ¬ v 61 := u4x0 h.g36.c6834 b32 b83 b46
  have b68 : ¬ v 68 := u5x0 h.g37.c7005 b32 b77 b84 b46
  exact u5x5 h.g13.c2566 (neg2 b74) b25 b26 b61 b68

theorem d9617 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 43 ∨ v 47 ∨ v 40 ∨ v 46 ∨ v 26 ∨ ¬ v 22 ∨ v 70 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u4x2 h.g14.c2971 (neg2 b89) b26 b70
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b83 : v 83 := u4x3 h.g37.c6888 (neg2 b63) b46 b32
  have b48 : ¬ v 48 := u4x3 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27)
  exact u4x4 h.g42.c7584 b6 (neg2 b76) (neg2 b83) b48

theorem d9618 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 47 ∨ v 46 ∨ v 29 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9615 v h) b46 b32 b25
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b33 : v 33 := u4x1 h.g39.c7189 b26 b40 b88
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b89 : ¬ v 89 := u10x0 (d9617 v h) (neg2 b43) b47 b40 b46 b26 (neg2 b22) b70 b32 b6
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : v 7 := u10x1 (d9616 v h) b89 (neg2 b74) b46 b26 b25 b29 b36 b32 b6
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  exact u5x5 h.g24.c4197 (neg2 b74) b46 b54 b61 b49

theorem d9619 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 74 ∨ v 26 ∨ v 25 ∨ v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u4x0 h.g29.c4896 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  exact u5x5 h.g13.c2566 (neg2 b74) b25 b26 b61 b68

theorem d9620 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 29 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9615 v h) b46 b32 b25
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b43 : v 43 := u6x0 (d9619 v h) (neg2 b74) b26 b25 b29 b36
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  exact u9x9 (d9618 v h) (neg2 b43) b47 b46 b29 b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)

theorem d9621 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b46 : v 46 := u7x0 (d9620 v h) b29 b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b81 : ¬ v 81 := u6x1 (d9604 v h) b43 b26 b25 b36 b29
  have b74 : ¬ v 74 := u6x1 (d9619 v h) b43 b26 b25 b29 b36
  exact u4x4 h.g39.c7165 b26 b74 b81 b88

theorem d9622 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 46 ∨ v 88 ∨ v 32 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u4x0 h.g38.c7056 b39 b32 b46
  have b55 : ¬ v 55 := u4x0 h.g36.c6678 b39 b32 b46
  have b68 : ¬ v 68 := u4x0 h.g37.c7029 b32 b39 b46
  have b62 : ¬ v 62 := u4x0 h.g37.c6867 b39 b32 b46
  have b54 : ¬ v 54 := u4x0 h.g36.c6651 b32 b39 b46
  have b61 : ¬ v 61 := u4x0 h.g37.c6840 b32 b39 b46
  have b25 : v 25 := u4x3 (d9615 v h) b39 b46 b32
  have b81 : ¬ v 81 := u5x0 h.g25.c4384 b46 b55 b62 b69
  have b74 : ¬ v 74 := u5x0 h.g24.c4195 b46 b54 b61 b68
  have b22 : ¬ v 22 := u4x1 h.g0.c45 (neg2 b1) (neg2 b4) (neg2 b25)
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d9623 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 74 ∨ v 40 ∨ v 46 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  exact u5x5 h.g24.c4213 (neg2 b74) b46 b47 b61 b68

theorem d9624 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 7 ∨ v 71 ∨ v 25 ∨ v 46 ∨ v 33 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b60 : ¬ v 60 := u5x0 h.g36.c6807 b25 b32 b83 b46
  have b67 : ¬ v 67 := u5x0 h.g37.c6996 b25 b32 b84 b46
  exact u4x4 h.g16.c3133 b32 b33 b60 b67

theorem d9625 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 43 ∨ ¬ v 47 ∨ ¬ v 26 ∨ v 40 ∨ v 46 ∨ v 70 ∨ v 88 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x3 h.g37.c6891 (neg2 b63) b46 b32
  have b83 : v 83 := u4x3 h.g37.c6888 (neg2 b63) b46 b32
  have b27 : v 27 := u4x0 h.g43.c7660 (neg2 b76) b81 b88
  have b48 : v 48 := u4x3 h.g42.c7584 b6 (neg2 b76) (neg2 b83)
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d9626 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b39 : v 39 := u6x0 (d9622 v h) b46 b88 b32 (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b71 : ¬ v 71 := u4x1 h.g27.c4561 b22 b36 b88
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b47 : v 47 := u5x0 (d9623 v h) (neg2 b74) b40 b46 b33
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b85 : ¬ v 85 := u11x0 (d9625 v h) b43 (neg2 b47) (neg2 b26) b40 b46 b70 b88 b36 b32 b6
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b7 : v 7 := u8x1 (d9624 v h) b85 b71 b25 b46 b33 b32 b6
  have b60 : ¬ v 60 := u5x0 h.g36.c6807 b25 b32 b83 b46
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  exact u4x4 h.g16.c3135 b32 b33 b60 b35

theorem d9627 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 7 ∨ v 26 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ v 39 ∨ v 47 ∨ v 33 ∨ v 70 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u5x0 h.g14.c2863 b22 b26 b63 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  exact u5x5 h.g20.c3709 (neg2 b74) b39 b54 b61 b68

theorem d9628 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 25 ∨ v 43 ∨ v 47 ∨ ¬ v 46 ∨ v 33 ∨ v 88 ∨ v 36 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b48 : v 48 := u4x3 h.g42.c7584 b6 (neg2 b76) (neg2 b83)
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  exact u4x4 h.g3.c374 (neg2 b25) (neg2 b46) (neg2 b27) (neg2 b48)

theorem d9629 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 81 ∨ v 26 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ ¬ v 40 ∨ v 39 ∨ ¬ v 46 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b85 : ¬ v 85 := u5x0 h.g14.c2863 b22 b26 b63 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b7 : v 7 := u12x1 (d9627 v h) b63 b26 (neg2 b74) b71 b22 b39 b47 b33 b70 b32 b6
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b69 : ¬ v 69 := u5x4 h.g20.c3710 (neg2 b74) b39 b54 b61
  have b62 : v 62 := u5x3 h.g16.c3223 (neg2 b81) b32 b55 b69
  exact u4x4 h.g49.c8514 (neg2 b62) b42 b35 b49

theorem d9630 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 22 ∨ ¬ v 40 ∨ v 39 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b71 : ¬ v 71 := u4x1 h.g27.c4561 b22 b36 b88
  have b46 : v 46 := u6x0 (d9626 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b81 : v 81 := u4x2 h.g39.c7183 b26 b33 b88
  have b63 : v 63 := u14x0 (d9629 v h) (neg2 b81) b26 (neg2 b74) b71 b22 (neg2 b40) b39 (neg2 b46) (neg2 b29) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b49 : v 49 := u4x3 h.g23.c4029 b43 b47 (neg2 b63)
  have b25 : ¬ v 25 := u9x1 (d9628 v h) (neg2 b63) b43 b47 (neg2 b46) b33 b88 b36 b6
  have b90 : ¬ v 90 := u4x3 h.g42.c7583 b6 (neg2 b76) (neg2 b83)
  have b48 : v 48 := u4x3 h.g42.c7584 b6 (neg2 b76) (neg2 b83)
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  exact u5x5 h.g13.c2568 (neg2 b74) b25 b26 b61 b28

theorem d9631 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ v 22 ∨ v 39 ∨ v 43 ∨ v 33 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b60 : ¬ v 60 := u5x0 h.g29.c4845 b22 b76 b83 b43
  have b67 : ¬ v 67 := u5x0 h.g30.c5040 b22 b77 b36 b43
  exact u4x4 h.g16.c3133 b32 b33 b60 b67

theorem d9632 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 26 ∨ v 22 ∨ ¬ v 40 ∨ v 39 ∨ v 43 ∨ v 47 ∨ v 33 ∨ v 70 ∨ v 88 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : v 89 := u9x0 (d9631 v h) b7 b22 b39 b43 b33 b36 b32 b6
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b83 : v 83 := u5x3 h.g40.c7373 (neg2 b63) b47 b33 (neg2 b89)
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  have b85 : v 85 := u4x3 h.g42.c7582 b6 (neg2 b76) (neg2 b83)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b41 : ¬ v 41 := u4x3 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27)
  exact u5x5 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b41 b70

theorem d9633 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 40 ∨ v 39 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u6x0 (d9626 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b26 : v 26 := u9x0 (d9630 v h) b22 (neg2 b40) b39 b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u13x0 (d9632 v h) (neg2 b26) b22 (neg2 b40) b39 b43 b47 b33 b70 b88 b36 b32 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d9634 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ ¬ v 81 ∨ v 39 ∨ v 43 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b62 : ¬ v 62 := u5x0 h.g29.c4899 b36 b76 b83 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5094 b36 b77 b43
  exact u5x5 h.g16.c3223 (neg2 b81) b32 b55 b62 b69

theorem d9635 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 26 ∨ ¬ v 22 ∨ v 33 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u4x2 h.g18.c3463 (neg2 b89) b33 b70
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27) (neg2 b34)

theorem d9636 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 39 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u6x0 (d9626 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b22 : v 22 := u8x0 (d9633 v h) (neg2 b40) b39 b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b81 : v 81 := u4x2 h.g39.c7183 b26 b33 b88
  have b89 : ¬ v 89 := u6x0 (d9635 v h) b26 (neg2 b22) b33 (neg2 b29) b70
  have b7 : v 7 := u8x1 (d9634 v h) b89 (neg2 b81) b39 b43 b36 b32 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d9637 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u6x0 (d9626 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u7x0 (d9636 v h) b39 b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b74 : ¬ v 74 := u5x0 h.g20.c3727 b39 b40 b61 b68
  exact u4x4 h.g27.c4552 b22 b74 b36 b88

theorem d9638 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b29 : v 29 := u6x0 (d9621 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b46 : v 46 := u6x0 (d9626 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b39 : v 39 := u6x0 (d9637 v h) b70 b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b85 : ¬ v 85 := u5x0 h.g21.c3835 b36 b40 b63 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4321 b43 b47 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d9639 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 22 ∨ ¬ v 84 ∨ v 82 ∨ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ ¬ v 57 ∨ v 63 ∨ v 43 ∨ v 39 ∨ v 36 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b89 : v 89 := u9x0 (d9631 v h) b7 b22 b39 b43 b33 b36 b32 b6
  have b49 : v 49 := u5x4 h.g48.c8367 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b35 : v 35 := u4x3 h.g18.c3459 (neg2 b89) b33 b63
  have b34 : v 34 := u4x1 h.g43.c7805 (neg2 b54) b82 (neg2 b90)
  exact u4x4 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35) (neg2 b49)

theorem d9640 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 46 ∨ ¬ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  exact u5x5 h.g26.c4484 (neg2 b84) b49 b47 b62 (neg2 b70)

theorem d9641 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u5x0 (d9638 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b46 : v 46 := u4x1 h.g38.c7083 (neg2 b70) b32 b39
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b48 : v 48 := u4x2 h.g23.c4031 b43 b47 (neg2 b70)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b28 : v 28 := u4x0 h.g46.c8149 (neg2 b77) (neg2 b84) b88
  have b7 : ¬ v 7 := u7x0 (d9640 v h) (neg2 b29) (neg2 b46) (neg2 b70) (neg2 b5) (neg2 b4) (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b22 : v 22 := u14x1 (d9639 v h) b7 (neg2 b84) b82 b33 (neg2 b77) (neg2 b48) (neg2 b57) b63 b43 b39 b36 b32 b6
  have b89 : v 89 := u4x3 h.g36.c6649 (neg2 b54) b32 b39
  have b35 : v 35 := u5x4 h.g18.c3450 (neg2 b89) b33 (neg2 b54) b63
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9642 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u5x0 (d9641 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b70 : v 70 := u5x0 (d9638 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b46 : ¬ v 46 := u4x3 h.g1.c108 (neg2 b1) (neg2 b43) (neg2 b4)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b48 : v 48 := u4x2 h.g24.c4112 b46 b47 (neg2 b70)
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b83 : v 83 := u5x3 h.g36.c6807 (neg2 b60) b25 b32 b46
  have b76 : v 76 := u5x2 h.g39.c7281 (neg2 b60) b26 b40 b47
  exact u4x4 h.g43.c7663 b27 (neg2 b76) (neg2 b83) b88

theorem d9643 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x0 (d9614 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b70 : v 70 := u5x0 (d9638 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u5x0 (d9641 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b29 : v 29 := u5x0 (d9642 v h) b36 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b81 : ¬ v 81 := u4x3 h.g38.c7080 (neg2 b70) b46 b32
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b28 : v 28 := u4x0 h.g46.c8146 (neg2 b77) b81 b88
  have b49 : ¬ v 49 := u4x3 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28)
  have b7 : ¬ v 7 := u4x2 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b28)
  exact u4x4 h.g45.c8061 b7 b71 (neg2 b84) b49

theorem d9644 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x3 (d9610 v h) b39 b70 b46 b32
  exact u6x6 (d9622 v h) b39 b46 b88 b32 (neg2 b4) (neg2 b1)

theorem d9645 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 29 ∨ v 43 ∨ v 70 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : ¬ v 55 := u4x0 h.g36.c6677 b39 b32 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g38.c7055 b39 b32 (neg2 b88)
  have b63 : v 63 := u5x3 h.g22.c3916 (neg2 b88) b39 b40 b70
  have b83 : ¬ v 83 := u4x0 h.g7.c853 b6 b55 b69
  exact u4x4 h.g30.c4944 (neg2 b63) b43 b29 b83

theorem d9646 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 88 ∨ v 47 ∨ v 40 ∨ v 39 ∨ v 32 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b74 : ¬ v 74 := u5x0 h.g20.c3727 b39 b40 b61 b68
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d9647 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 7 ∨ v 26 ∨ v 78 ∨ v 22 ∨ v 43 ∨ v 47 ∨ v 70 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b85 : ¬ v 85 := u5x0 h.g14.c2863 b22 b26 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b60 : ¬ v 60 := u5x0 h.g29.c4845 b22 b76 b83 b43
  have b67 : ¬ v 67 := u5x0 h.g41.c7470 b26 b77 b40 b47
  exact u4x4 h.g20.c3619 b39 b40 b60 b67

theorem d9648 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 26 ∨ v 22 ∨ v 29 ∨ v 43 ∨ v 47 ∨ ¬ v 46 ∨ v 70 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u8x0 (d9645 v h) b29 b43 b70 b40 b39 b32 b6
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b63 : v 63 := u12x0 (d9647 v h) b7 b26 b78 b22 b43 b47 b70 b40 b39 b32 b6
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b48 : v 48 := u4x3 h.g42.c7584 b6 (neg2 b76) (neg2 b83)
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  have b90 : ¬ v 90 := u5x4 h.g44.c7880 (neg2 b64) b6 (neg2 b76) (neg2 b83)
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b25 : ¬ v 25 := u4x0 h.g3.c374 (neg2 b46) (neg2 b27) (neg2 b48)
  have b62 : ¬ v 62 := u5x0 h.g37.c6862 b39 b32 (neg2 b81) b90
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b68 : ¬ v 68 := u5x4 h.g16.c3233 (neg2 b81) b32 (neg2 b54) b62
  exact u5x5 h.g13.c2566 (neg2 b74) b25 b26 b61 b68

theorem d9649 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 22 ∨ v 29 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b46 : v 46 := u5x0 (d9644 v h) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b88 : ¬ v 88 := u8x0 (d9645 v h) b29 b43 b70 b40 b39 b32 b6
  have b33 : v 33 := u8x0 (d9646 v h) b88 b47 b40 b39 b32 (neg2 b5) (neg2 b1)
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b7 : v 7 := u12x0 (d9648 v h) b26 b22 b29 b43 b47 (neg2 b46) b70 b40 b39 b32 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b61 : v 61 := u5x3 h.g20.c3729 (neg2 b74) b39 b40 b42
  exact u4x4 h.g48.c8487 (neg2 b61) b35 b42 b49

theorem d9650 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ ¬ v 81 ∨ v 47 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b69 : ¬ v 69 := u5x0 h.g41.c7518 b40 b77 b84 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  exact u5x5 h.g16.c3223 (neg2 b81) b32 b55 b62 b69

theorem d9651 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 26 ∨ ¬ v 81 ∨ v 78 ∨ ¬ v 33 ∨ v 29 ∨ v 43 ∨ v 47 ∨ v 70 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b88 : ¬ v 88 := u8x0 (d9645 v h) b29 b43 b70 b40 b39 b32 b6
  have b89 : v 89 := u8x0 (d9650 v h) b7 (neg2 b81) b47 b40 b39 b32 b6
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  have b34 : v 34 := u5x3 h.g17.c3346 (neg2 b85) b29 (neg2 b54) b70
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d9652 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 29 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b46 : v 46 := u5x0 (d9644 v h) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b88 : ¬ v 88 := u8x0 (d9645 v h) b29 b43 b70 b40 b39 b32 b6
  have b33 : v 33 := u8x0 (d9646 v h) b88 b47 b40 b39 b32 (neg2 b5) (neg2 b1)
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b26 : v 26 := u7x0 (d9649 v h) b22 b29 b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u13x0 (d9651 v h) (neg2 b26) (neg2 b81) b78 (neg2 b33) b29 b43 b47 b70 b40 b39 b32 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  exact u4x4 h.g46.c8163 b28 b35 b42 b49

theorem d9653 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 7 ∨ v 26 ∨ v 47 ∨ v 40 ∨ v 39 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b67 : ¬ v 67 := u5x0 h.g41.c7470 b26 b77 b40 b47
  have b60 : ¬ v 60 := u5x0 h.g39.c7281 b26 b76 b40 b47
  exact u4x4 h.g20.c3619 b39 b40 b60 b67

theorem d9654 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 26 ∨ ¬ v 22 ∨ v 70 ∨ v 40 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d9655 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u5x0 (d9644 v h) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b88 : ¬ v 88 := u8x0 (d9645 v h) b29 b43 b70 b40 b39 b32 b6
  have b33 : v 33 := u8x0 (d9646 v h) b88 b47 b40 b39 b32 (neg2 b5) (neg2 b1)
  have b22 : v 22 := u6x0 (d9652 v h) b29 b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b7 : v 7 := u7x1 (d9653 v h) b54 b26 b47 b40 b39 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  exact u4x4 h.g46.c8163 b28 b35 b42 b49

theorem d9656 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u5x0 (d9644 v h) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b29 : v 29 := u5x0 (d9655 v h) b70 (neg2 b5) (neg2 b4) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b88 : v 88 := u8x1 (d9646 v h) b33 b47 b40 b39 b32 (neg2 b5) (neg2 b1)
  exact u5x5 h.g18.c3430 (neg2 b88) b32 b33 b63 b70

theorem d9657 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 77 ∨ v 75 ∨ v 63 ∨ v 47 ∨ v 40 ∨ v 39 ∨ v 32 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : v 89 := u8x0 (d9650 v h) b7 (neg2 b81) b47 b40 b39 b32 b6
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b42 : v 42 := u5x4 h.g22.c3936 (neg2 b89) b40 (neg2 b55) b63
  have b41 : v 41 := u4x1 h.g44.c7820 (neg2 b55) b75 (neg2 b90)
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d9658 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b70 : v 70 := u4x0 (d9656 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u4x1 h.g38.c7083 (neg2 b70) b32 b39
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u5x0 h.g47.c8289 b35 (neg2 b77) b42 b49
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d9659 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u4x0 (d9570 v h) (neg2 b5) (neg2 b1) (neg2 b4)
  have b32 : ¬ v 32 := u4x0 (d9606 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x0 (d9643 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b70 : v 70 := u4x0 (d9656 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u4x1 h.g38.c7083 (neg2 b70) b32 b39
  have b47 : ¬ v 47 := u4x3 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b48 : v 48 := u4x2 h.g23.c4031 b43 b47 (neg2 b70)
  have b29 : ¬ v 29 := u4x1 h.g0.c67 (neg2 b1) (neg2 b5) (neg2 b33)
  have b88 : ¬ v 88 := u5x4 (d9103 v h) b39 (neg2 b77) b32 (neg2 b4)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b28 : v 28 := u4x0 h.g46.c8149 (neg2 b77) (neg2 b84) b88
  have b7 : ¬ v 7 := u4x0 (d9658 v h) (neg2 b5) (neg2 b4) (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b85 : v 85 := u4x3 h.g45.c8065 b7 (neg2 b77) b78
  have b81 : ¬ v 81 := u13x1 (d9657 v h) b7 (neg2 b84) (neg2 b48) (neg2 b57) (neg2 b77) b75 b63 b47 b40 b39 b32 b6
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b68 : ¬ v 68 := u5x4 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b74 : v 74 := u4x1 h.g42.c7651 b27 b81 b88
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  exact u5x5 h.g20.c3730 (neg2 b74) b39 b40 (neg2 b62) b68

theorem d9660 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 54 ∨ v 55 ∨ v 90 ∨ v 47 ∨ ¬ v 43 ∨ v 46 ∨ v 36 ∨ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b60 : ¬ v 60 := u5x0 h.g29.c4867 b22 b29 b36 b90
  have b67 : v 67 := u4x3 h.g23.c4105 b46 b47 b60
  have b49 : v 49 := u4x3 h.g24.c4107 b46 b47 b60
  have b91 : v 91 := u5x4 h.g30.c5056 (neg2 b67) b22 b29 b36
  have b78 : ¬ v 78 := u5x0 h.g13.c2657 b22 b55 b62 (neg2 b67)
  have b71 : ¬ v 71 := u5x0 h.g12.c2468 b22 b54 b61 (neg2 b67)
  have b7 : ¬ v 7 := u4x2 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b49)
  exact u4x4 h.g45.c8057 b7 b71 b78 (neg2 b91)

theorem d9661 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 25 ∨ v 61 ∨ v 6 ∨ ¬ v 88 ∨ v 46 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u4x0 h.g5.c657 b5 b6 b7
  have b76 : ¬ v 76 := u5x0 h.g5.c678 b6 b5 b61 b7
  have b56 : ¬ v 56 := u5x0 h.g36.c6686 b46 b75 b39 (neg2 b88)
  have b63 : ¬ v 63 := u4x0 h.g37.c6876 b46 b76 b39
  exact u5x5 h.g14.c2926 (neg2 b88) b25 b56 b63 b70

theorem d9662 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 ∨ ¬ v 88 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b22 : v 22 := u10x0 (d9660 v h) b54 b55 b90 b47 (neg2 b43) b46 b36 b29 (neg2 b1)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b7 : v 7 := u9x0 (d9661 v h) b25 b61 b6 (neg2 b88) b46 b39 b70 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b81 : ¬ v 81 := u5x0 h.g26.c4404 b46 b47 b62 b49
  exact u4x4 h.g46.c8157 b28 b35 b81 b49

theorem d9663 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 48 ∨ v 34 ∨ v 47 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b91 : v 91 := u5x4 h.g30.c5056 (neg2 b67) b22 b29 b36
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b57 : ¬ v 57 := u4x3 h.g8.c1086 (neg2 b91) b7 b5
  have b76 : v 76 := u4x2 h.g37.c6876 (neg2 b63) b46 b39
  have b26 : v 26 := u4x1 h.g12.c2405 b22 b57 (neg2 b67)
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b41 : v 41 := u4x2 h.g45.c8001 (neg2 b68) b34 b48
  have b54 : ¬ v 54 := u4x1 h.g15.c3050 b29 b34 (neg2 b68)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  exact u4x4 h.g13.c2609 (neg2 b76) b27 b54 (neg2 b67)

theorem d9664 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 88 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u10x0 (d9662 v h) b47 (neg2 b88) b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b49 : v 49 := u4x3 h.g24.c4113 b46 b47 b48
  have b7 : ¬ v 7 := u4x2 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b49)
  have b22 : v 22 := u11x0 (d9663 v h) b7 b48 b34 b47 (neg2 b40) b46 b36 b29 b39 b5
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b77 : v 77 := u5x2 h.g37.c6984 (neg2 b67) b25 b39 b46
  have b84 : v 84 := u5x3 h.g45.c7968 (neg2 b67) b27 b34 b48
  exact u4x4 h.g45.c8068 b7 (neg2 b77) (neg2 b84) b85

theorem d9665 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 90 ∨ v 89 ∨ ¬ v 47 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u5x0 h.g28.c4678 b22 b29 b36 b89
  have b60 : ¬ v 60 := u5x0 h.g29.c4867 b22 b29 b36 b90
  have b49 : v 49 := u4x3 h.g23.c4089 b46 b53 b60
  have b42 : v 42 := u4x3 h.g20.c3603 b39 b53 b60
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d9666 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 47 ∨ ¬ v 88 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b22 : v 22 := u9x0 (d9665 v h) b90 b89 (neg2 b47) (neg2 b40) b46 b36 b29 b39
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b7 : v 7 := u9x0 (d9661 v h) b25 b61 b6 (neg2 b88) b46 b39 b70 b5
  have b63 : v 63 := u5x3 h.g14.c2944 (neg2 b88) b25 b26 b70
  have b27 : v 27 := u5x3 h.g14.c2950 (neg2 b88) b25 b26 b70
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b76 : v 76 := u4x2 h.g37.c6876 (neg2 b63) b46 b39
  have b48 : ¬ v 48 := u4x3 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27)
  exact u5x5 h.g24.c4251 (neg2 b76) b48 b54 b61 b49

theorem d9667 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 7 ∨ v 22 ∨ v 48 ∨ ¬ v 88 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b91 : ¬ v 91 := u5x0 h.g8.c1081 b7 b5 b63 b70
  have b56 : v 56 := u5x2 h.g22.c3898 (neg2 b88) b39 b63 b70
  have b67 : ¬ v 67 := u5x0 h.g30.c5056 b22 b29 b36 b91
  exact u4x4 h.g23.c4102 b46 (neg2 b56) b48 b67

theorem d9668 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 7 ∨ v 34 ∨ ¬ v 47 ∨ v 85 ∨ ¬ v 40 ∨ v 46 ∨ v 29 ∨ v 39 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b69 : ¬ v 69 := u4x0 h.g38.c7038 b39 b77 b46
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  exact u5x5 h.g16.c3166 (neg2 b78) b29 b33 b34 b69

theorem d9669 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 22 ∨ v 48 ∨ v 34 ∨ ¬ v 47 ∨ v 85 ∨ ¬ v 88 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u11x0 (d9667 v h) b7 b22 b48 (neg2 b88) b46 b36 b29 b39 b70 b5
  have b76 : v 76 := u4x2 h.g37.c6876 (neg2 b63) b46 b39
  have b49 : ¬ v 49 := u10x0 (d9668 v h) b7 b34 (neg2 b47) b85 (neg2 b40) b46 b29 b39 b5
  have b56 : ¬ v 56 := u4x1 h.g23.c4101 b46 (neg2 b63) b49
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b62 : ¬ v 62 := u5x3 h.g22.c3901 (neg2 b88) b39 b56 b70
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  exact u4x4 h.g6.c840 (neg2 b82) b5 b62 b7

theorem d9670 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 48 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 88 ∨ v 46 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b56 : ¬ v 56 := u4x1 h.g23.c4104 b46 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b63 : v 63 := u5x3 h.g22.c3898 (neg2 b88) b39 b56 b70
  exact u4x4 h.g37.c6876 (neg2 b63) b46 b76 b39

theorem d9671 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 40 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b47 : v 47 := u10x0 (d9664 v h) (neg2 b88) (neg2 b40) b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u11x0 (d9666 v h) (neg2 b47) (neg2 b88) (neg2 b40) b46 b36 b29 b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b7 : ¬ v 7 := u11x0 (d9670 v h) b48 b34 (neg2 b43) (neg2 b88) b46 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b49 : ¬ v 49 := u10x0 (d9668 v h) b7 b34 (neg2 b47) b85 (neg2 b40) b46 b29 b39 b5
  have b22 : v 22 := u14x1 (d9669 v h) b7 b48 b34 (neg2 b47) b85 (neg2 b88) (neg2 b40) b46 b36 b29 b39 b70 b5
  have b53 : v 53 := u4x1 h.g23.c4095 b46 b48 b49
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  exact u5x5 h.g14.c2941 (neg2 b88) b25 (neg2 b53) b27 b70

theorem d9672 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 84 ∨ v 61 ∨ v 90 ∨ v 6 ∨ v 25 ∨ v 46 ∨ v 39 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u4x0 h.g5.c657 b5 b6 b7
  have b77 : ¬ v 77 := u4x0 h.g6.c711 b7 b5 b6
  have b76 : ¬ v 76 := u5x0 h.g5.c678 b6 b5 b61 b7
  have b83 : ¬ v 83 := u4x0 h.g7.c873 b6 b5 b7
  have b53 : ¬ v 53 := u5x0 h.g35.c6606 b25 b75 b39 b46
  have b67 : ¬ v 67 := u5x0 h.g37.c6978 b25 b77 b84 b46
  have b60 : ¬ v 60 := u5x0 h.g36.c6787 b25 b76 b83 b90
  exact u4x4 h.g23.c4087 b46 b53 b60 b67

theorem d9673 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 88 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b7 : v 7 := u9x0 (d9672 v h) b84 b61 b90 b6 b25 b46 b39 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b81 : v 81 := u4x2 h.g46.c8155 b28 b35 b88
  exact u5x5 h.g13.c2739 (neg2 b81) b25 b55 b62 b28

theorem d9674 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 47 ∨ v 34 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 22 ∨ v 88 ∨ v 46 ∨ v 39 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b49 : v 49 := u4x3 h.g24.c4113 b46 b47 b48
  have b84 : v 84 := u5x3 h.g45.c7968 (neg2 b67) b27 b34 b48
  have b77 : v 77 := u5x2 h.g37.c6984 (neg2 b67) b25 b39 b46
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  exact u4x4 h.g46.c8149 b28 (neg2 b77) (neg2 b84) b88

theorem d9675 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 34 ∨ ¬ v 6 ∨ v 25 ∨ v 88 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 39 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b81 : v 81 := u4x2 h.g43.c7669 b27 b34 b88
  have b43 : ¬ v 43 := u10x0 (d9674 v h) b47 b34 (neg2 b6) b25 (neg2 b22) b88 b46 b39 (neg2 b1)
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  exact u5x5 h.g26.c4402 (neg2 b81) b46 b47 b62 b69

theorem d9676 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 48 ∨ ¬ v 47 ∨ ¬ v 81 ∨ v 27 ∨ v 25 ∨ ¬ v 22 ∨ v 46 ∨ v 36 ∨ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g14.c2977 b26 b27 b70
  have b28 : v 28 := u4x1 (d9538 v h) b27 b26 b25
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b49 : ¬ v 49 := u4x3 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b28)
  exact u5x5 h.g26.c4392 (neg2 b81) b46 b55 b48 b49

theorem d9677 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 47 ∨ v 70 ∨ ¬ v 81 ∨ v 27 ∨ v 25 ∨ ¬ v 22 ∨ v 46 ∨ v 36 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u11x0 (d9676 v h) b48 (neg2 b47) (neg2 b81) b27 b25 (neg2 b22) b46 b36 b29 b70
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  exact u5x5 h.g13.c2737 (neg2 b81) b25 b55 b62 b69

theorem d9678 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b88 : ¬ v 88 := u9x0 (d9671 v h) (neg2 b40) b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b6 : v 6 := u9x0 (d9673 v h) b88 b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b81 : v 81 := u4x2 h.g43.c7669 b27 b34 b88
  have b41 : v 41 := u4x2 h.g43.c7675 b27 b34 b88
  have b47 : v 47 := u10x0 (d9675 v h) b34 (neg2 b6) b25 b88 b46 b36 b29 b39 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  exact u10x10 (d9677 v h) b48 (neg2 b47) b70 (neg2 b81) b27 b25 (neg2 b22) b46 b36 b29

theorem d9679 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 55 ∨ ¬ v 76 ∨ v 62 ∨ v 85 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b78 : v 78 := u4x2 h.g42.c7579 b6 (neg2 b76) b85
  exact u5x5 h.g16.c3143 (neg2 b78) b29 b55 b62 (neg2 b68)

theorem d9680 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u8x0 (d9678 v h) b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b62 : ¬ v 62 := u5x3 h.g22.c3919 (neg2 b88) b39 b40 b70
  have b63 : v 63 := u5x3 h.g22.c3916 (neg2 b88) b39 b40 b70
  have b43 : v 43 := u6x0 (d9590 v h) (neg2 b88) b36 b29 (neg2 b4) (neg2 b1)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b76 : v 76 := u4x2 h.g37.c6876 (neg2 b63) b46 b39
  have b55 : ¬ v 55 := u4x0 h.g36.c6660 b39 b75 b46
  have b56 : ¬ v 56 := u5x0 h.g36.c6686 b46 b75 b39 (neg2 b88)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b6 : v 6 := u7x0 (d9679 v h) b55 (neg2 b76) b62 b85 b29 b5
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b68 : ¬ v 68 := u5x0 h.g45.c7986 b34 (neg2 b76) b84 b48
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d9681 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b88 : ¬ v 88 := u8x0 (d9680 v h) b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b6 : v 6 := u9x0 (d9673 v h) b88 b46 b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b47 : v 47 := u10x0 (d9675 v h) b34 (neg2 b6) b25 b88 b46 b36 b29 b39 (neg2 b1)
  have b81 : v 81 := u4x2 h.g43.c7669 b27 b34 b88
  have b48 : v 48 := u10x0 (d9677 v h) (neg2 b47) b70 (neg2 b81) b27 b25 (neg2 b22) b46 b36 b29
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  exact u5x5 h.g13.c2737 (neg2 b81) b25 b55 b62 b69

theorem d9682 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u7x0 (d9681 v h) b36 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b63 : ¬ v 63 := u4x0 h.g30.c4950 b43 b29 b36
  have b56 : ¬ v 56 := u4x0 h.g29.c4761 b43 b29 b36
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4707 b29 b36 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4896 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  have b85 : ¬ v 85 := u5x0 h.g21.c3817 b36 b56 b63 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4303 b43 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g24.c4114 b43 b54 b61 b68
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9683 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 6 ∨ ¬ v 88 ∨ v 46 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x0 h.g5.c657 b5 b6 b7
  have b76 : ¬ v 76 := u4x0 h.g5.c684 b6 b5 b7
  have b56 : ¬ v 56 := u5x0 h.g36.c6686 b46 b75 b39 (neg2 b88)
  have b63 : ¬ v 63 := u4x0 h.g37.c6876 b46 b76 b39
  exact u5x5 h.g22.c3898 (neg2 b88) b39 b56 b63 b70

theorem d9684 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 83 ∨ v 82 ∨ v 42 ∨ v 90 ∨ v 89 ∨ v 29 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u5x0 h.g28.c4672 b22 b29 b82 b89
  have b60 : ¬ v 60 := u5x0 h.g29.c4861 b22 b29 b83 b90
  exact u4x4 h.g20.c3603 b39 b53 b60 b42

theorem d9685 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 88 ∨ v 46 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u6x0 (d9682 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u7x0 (d9683 v h) b6 (neg2 b88) b46 b39 b70 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : ¬ v 69 := u4x0 h.g38.c7038 b39 b77 b46
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b22 : v 22 := u8x0 (d9684 v h) b83 b82 b42 b90 b89 b29 b39
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b53 : ¬ v 53 := u5x0 h.g47.c8263 b28 b35 b82 b89
  have b60 : ¬ v 60 := u5x0 h.g48.c8458 b28 b35 b42 b90
  have b67 : ¬ v 67 := u5x0 h.g37.c6978 b25 b77 b84 b46
  exact u4x4 h.g23.c4087 b46 b53 b60 b67

theorem d9687 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 56 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : v 48 := u4x1 h.g44.c7866 (neg2 b56) b34 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  exact u4x4 h.g48.c8352 (neg2 b56) b49 b35 b42

theorem d9688 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 46 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u6x0 (d9682 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u8x0 (d9685 v h) (neg2 b88) b46 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b55 : ¬ v 55 := u5x2 h.g22.c3913 (neg2 b88) b39 b41 b70
  have b56 : v 56 := u5x2 h.g22.c3904 (neg2 b88) b39 b41 b70
  have b75 : v 75 := u5x2 h.g36.c6686 (neg2 b56) b46 b39 (neg2 b88)
  have b48 : v 48 := u4x1 h.g44.c7866 (neg2 b56) b34 b41
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b89 : ¬ v 89 := u4x3 h.g38.c7097 b5 (neg2 b75) (neg2 b82)
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b7 : ¬ v 7 := u7x0 (d9687 v h) (neg2 b56) (neg2 b6) (neg2 b36) (neg2 b32) (neg2 b4) (neg2 b1)
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b76 : v 76 := u4x2 h.g37.c6848 (neg2 b62) b39 (neg2 b88)
  have b68 : v 68 := u5x4 h.g21.c3766 (neg2 b76) b41 b54 (neg2 b62)
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  exact u5x5 h.g17.c3281 (neg2 b83) b34 b55 (neg2 b61) (neg2 b68)

theorem d9689 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 90 ∨ v 89 ∨ v 6 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 h.g5.c657 b5 b6 b7
  have b77 : ¬ v 77 := u4x0 h.g6.c711 b7 b5 b6
  have b84 : ¬ v 84 := u4x0 h.g7.c900 b7 b5 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c684 b6 b5 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c846 b5 b6 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1089 b7 b5 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c873 b6 b5 b7
  have b50 : ¬ v 50 := u5x0 h.g43.c7678 b6 b75 b82 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8353 b7 b76 b83 b90
  have b64 : ¬ v 64 := u5x0 h.g40.c7381 b5 b77 b84 b91
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d9690 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 77 ∨ v 25 ∨ v 62 ∨ v 55 ∨ v 46 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u5x4 h.g13.c2737 (neg2 b81) b25 b55 b62
  exact u5x5 h.g38.c7035 (neg2 b69) b39 b77 (neg2 b81) b46

theorem d9691 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 46 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u7x0 (d9688 v h) b46 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b36 : v 36 := u6x0 (d9682 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u6x0 (d9689 v h) b90 b89 b6 b29 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b74 : ¬ v 74 := u5x0 h.g20.c3711 b39 b54 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b81 : ¬ v 81 := u7x0 (d9690 v h) b77 b25 b62 b55 b46 b39
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d9692 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 81 ∨ v 41 ∨ v 34 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  exact u5x5 h.g26.c4390 (neg2 b81) b46 b55 b48 b69

theorem d9693 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 55 ∨ ¬ v 48 ∨ ¬ v 81 ∨ v 25 ∨ ¬ v 27 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u5x4 h.g25.c4386 (neg2 b81) b46 b55 b62
  have b28 : v 28 := u5x4 h.g13.c2739 (neg2 b81) b25 b55 b62
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9694 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 7 ∨ ¬ v 81 ∨ v 78 ∨ v 25 ∨ v 41 ∨ v 34 ∨ v 46 ∨ v 29 ∨ v 39 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : ¬ v 56 := u4x0 h.g36.c6687 b46 b75 b39
  have b53 : ¬ v 53 := u5x0 h.g35.c6603 b25 b75 (neg2 b81) b46
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b67 : v 67 := u4x3 h.g20.c3607 b39 b53 b41
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  exact u5x5 h.g37.c6984 (neg2 b67) b25 b77 b39 b46

end Cached8101.SevenCore
