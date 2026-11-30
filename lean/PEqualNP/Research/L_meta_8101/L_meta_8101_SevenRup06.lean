import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup05

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10495 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 71 ∨ v 42 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  have b54 : v 54 := u5x2 h.g20.c3630 (neg2 b71) b36 b61 b42
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  exact u4x4 h.g15.c3044 b29 (neg2 b54) b57 (neg2 b68)

theorem d10496 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u7x0 (d10494 v h) b42 b49 b36 b29 b5 b70
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b35 : v 35 := u7x0 (d10493 v h) b42 b49 b85 b36 b29 b5
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b90 : v 90 := u6x0 (d10495 v h) (neg2 b71) b42 b36 b29 b5
  have b6 : v 6 := u4x1 h.g8.c1042 (neg2 b90) b56 b70
  have b34 : v 34 := u4x1 h.g18.c3472 (neg2 b90) b56 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  exact u4x4 h.g19.c3540 b36 b40 b57 b42

theorem d10497 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 6 ∨ v 34 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b42 : ¬ v 42 := u7x1 (d10491 v h) b85 b49 b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u7x0 (d10496 v h) b42 b49 b36 b29 b5 b70
  have b41 : v 41 := u7x0 (d10494 v h) b42 b49 b36 b29 b5 b70
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b69 : v 69 := u5x4 h.g16.c3148 (neg2 b78) b29 b55 b34
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4245 b47 (neg2 b63) b49
  have b56 : ¬ v 56 := u5x0 h.g47.c8333 b49 b75 b42 (neg2 b91)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b71 : v 71 := u4x1 h.g33.c5794 b3 b38 b85
  exact u6x6 (d10495 v h) b90 (neg2 b71) b42 b36 b29 b5

theorem d10498 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 34 ∨ ¬ v 78 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b64 : ¬ v 64 := u5x4 h.g6.c734 (neg2 b78) b1 b5 (neg2 b57)
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d10499 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b42 : ¬ v 42 := u7x1 (d10491 v h) b85 b49 b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u7x0 (d10496 v h) b42 b49 b36 b29 b5 b70
  have b57 : ¬ v 57 := u6x0 (d10498 v h) b34 (neg2 b78) b29 b5 b70
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b6 : ¬ v 6 := u8x1 (d10497 v h) b57 b34 b49 b29 b5 b70 (neg2 b48)
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  exact u4x4 h.g8.c1033 (neg2 b89) b5 b6 b70

theorem d10500 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 34 ∨ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u7x0 (d10496 v h) b42 b49 b36 b29 b5 b70
  have b41 : v 41 := u7x0 (d10494 v h) b42 b49 b36 b29 b5 b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d10501 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b42 : ¬ v 42 := u7x1 (d10491 v h) b85 b49 b29 b5 b70 (neg2 b48)
  have b35 : v 35 := u7x0 (d10493 v h) b42 b49 b85 b36 b29 b5
  have b78 : v 78 := u7x0 (d10496 v h) b42 b49 b36 b29 b5 b70
  have b34 : v 34 := u6x0 (d10499 v h) b49 b29 b5 b70 (neg2 b48)
  have b7 : v 7 := u8x0 (d10500 v h) (neg2 b34) b42 b49 b36 b29 b5 b70
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10502 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 42 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10501 v h) b29 b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b35 : ¬ v 35 := u9x2 (d10485 v h) b78 b41 b85 (neg2 b42) b36 b29 b5 b70
  have b50 : v 50 := u7x0 (d10475 v h) (neg2 b71) b41 b35 b36 b29 b5
  have b7 : v 7 := u4x0 h.g46.c8074 b35 b78 b85
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  exact u4x4 h.g8.c1033 (neg2 b89) b5 b6 b70

theorem d10503 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 56 ∨ ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 85 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b71 : ¬ v 71 := u5x0 h.g4.c543 b1 b5 b61 b7
  have b75 : ¬ v 75 := u4x0 h.g5.c651 b5 b61 b7
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d10504 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10501 v h) b29 b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b78 : v 78 := u6x0 (d10502 v h) (neg2 b42) b29 b5 b70 (neg2 b48)
  have b6 : v 6 := u7x0 (d10453 v h) (neg2 b78) b85 b41 b29 b5 b70
  have b55 : ¬ v 55 := u7x0 (d10477 v h) (neg2 b78) b41 b36 b29 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b61 : v 61 := u8x0 (d10503 v h) (neg2 b56) (neg2 b6) (neg2 b42) (neg2 b49) b85 b5 (neg2 b48)
  have b35 : v 35 := u5x4 h.g16.c3147 (neg2 b78) b29 b55 (neg2 b61)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  exact u9x9 (d10486 v h) b34 (neg2 b78) b41 (neg2 b35) (neg2 b42) b36 b29 b5 b70

theorem d10505 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10504 v h) b29 b5 b70 (neg2 b48)
  have b49 : v 49 := u5x0 (d10501 v h) b29 b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b90 : v 90 := u6x0 (d10495 v h) (neg2 b71) b42 b36 b29 b5
  have b6 : v 6 := u4x1 h.g8.c1060 (neg2 b90) b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b62 : ¬ v 62 := u5x3 h.g20.c3633 (neg2 b71) b36 b54 b42
  have b82 : ¬ v 82 := u5x0 h.g6.c822 b5 b55 b62 b7
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d10506 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 78 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10507 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ ¬ v 48 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b85 : ¬ v 85 := u5x0 (d10492 v h) b36 b29 b5 b70
  have b49 : v 49 := u5x0 (d10501 v h) b29 b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10504 v h) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u5x0 (d10505 v h) b29 b5 b70 (neg2 b48)
  have b6 : v 6 := u6x0 (d10506 v h) (neg2 b78) b36 b29 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b90 : v 90 := u6x0 (d10495 v h) (neg2 b71) b42 b36 b29 b5
  have b54 : v 54 := u5x2 h.g20.c3633 (neg2 b71) b36 (neg2 b62) b42
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d10508 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ v 78 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4771 b1 (neg2 b71) b83 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b43 : v 43 := u5x1 h.g24.c4116 (neg2 b71) b54 b61 b49
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b64 : ¬ v 64 := u5x4 h.g4.c542 (neg2 b71) b1 b5 b61
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b82 : v 82 := u5x3 h.g47.c8345 (neg2 b56) b49 b35 (neg2 b91)
  have b50 : ¬ v 50 := u14x2 (d10424 v h) (neg2 b91) b47 b34 (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b5 b70 (neg2 b48)
  have b62 : v 62 := u5x3 h.g26.c4422 (neg2 b82) b47 (neg2 b56) b49
  have b76 : v 76 := u5x2 h.g40.c7330 (neg2 b62) b40 (neg2 b82) b90
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  exact u5x5 h.g13.c2604 (neg2 b76) b27 b54 b61 b28

theorem d10509 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 78 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b84 : ¬ v 84 := u9x0 (d10421 v h) (neg2 b6) (neg2 b71) (neg2 b7) b35 (neg2 b42) b49 (neg2 b36) b5
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b34 : v 34 := u10x0 (d10508 v h) (neg2 b6) b78 (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b45 : ¬ v 45 := u6x0 (d10474 v h) (neg2 b6) (neg2 b34) b78 b85 (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b68 : v 68 := u5x1 (d10391 v h) (neg2 b57) b78 b5 b70
  have b76 : v 76 := u5x2 h.g39.c7200 (neg2 b57) b5 b40 b47
  have b91 : ¬ v 91 := u9x3 (d10430 v h) b63 b90 (neg2 b57) b35 b41 b49 b5 b70
  have b69 : ¬ v 69 := u5x0 h.g45.c8014 b41 (neg2 b76) (neg2 b83) b91
  have b31 : v 31 := u4x1 h.g34.c6373 (neg2 b68) b84 b91
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b13 : v 13 := u4x1 h.g9.c1501 (neg2 b83) b55 b69
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b10 : ¬ v 10 := u4x0 h.g1.c182 (neg2 b31) (neg2 b13) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b72 : v 72 := u4x1 h.g33.c5823 b10 b38 b45
  exact u4x4 h.g31.c5155 b2 (neg2 b72) b37 b85

theorem d10510 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b6 : ¬ v 6 := u9x0 (d10509 v h) b78 (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d10511 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 71 ∨ v 90 ∨ v 41 ∨ v 34 ∨ ¬ v 78 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4774 b1 (neg2 b71) (neg2 b78) b90
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g27.c4585 b1 (neg2 b71) (neg2 b78) b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b43 : v 43 := u4x0 h.g22.c4008 b50 b57 b49
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b64 : ¬ v 64 := u5x4 h.g4.c542 (neg2 b71) b1 b5 b61
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b33 : v 33 := u5x2 h.g19.c3518 (neg2 b91) b35 b34 (neg2 b68)
  have b82 : v 82 := u5x3 h.g47.c8345 (neg2 b56) b49 b35 (neg2 b91)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b62 : v 62 := u5x3 h.g26.c4422 (neg2 b82) b47 (neg2 b56) b49
  have b76 : v 76 := u5x2 h.g40.c7330 (neg2 b62) b40 (neg2 b82) b90
  exact u5x5 h.g13.c2604 (neg2 b76) b27 b54 b61 b28

theorem d10512 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 41 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x1 h.g22.c3949 (neg2 b89) b41 b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10513 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 41 ∨ v 34 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b78 : v 78 := u8x0 (d10510 v h) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u12x1 (d10511 v h) b89 b90 b41 b34 (neg2 b78) (neg2 b42) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b76 : ¬ v 76 := u7x6 (d9497 v h) b33 b41 b83 b84 b34 b35
  have b69 : ¬ v 69 := u5x0 h.g45.c8020 b41 b34 b84 b91
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b62 : v 62 := u5x3 h.g6.c712 (neg2 b78) b1 b55 b69
  exact u5x5 h.g37.c6841 (neg2 b62) b39 b76 b83 b90

theorem d10514 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b90 : v 90 := u10x0 (d10513 v h) b41 b34 (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10515 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u8x0 (d10510 v h) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : v 41 := u9x0 (d10514 v h) b34 (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  exact u5x5 h.g40.c7339 (neg2 b62) b40 (neg2 b75) (neg2 b82) b90

theorem d10516 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 90 ∨ v 43 ∨ ¬ v 78 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4774 b1 (neg2 b71) (neg2 b78) b90
  have b50 : ¬ v 50 := u5x0 h.g27.c4587 b1 (neg2 b71) (neg2 b78) b43
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d10518 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10519 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 7 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u4x4 h.g37.c7029 (neg2 b68) b32 b39 b46

theorem d10520 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 61 ∨ v 32 ∨ v 71 ∨ v 43 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b7 : v 7 := u5x1 h.g47.c8184 (neg2 b50) b35 b82 b49
  have b68 : v 68 := u5x4 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61
  have b4 : ¬ v 4 := u7x0 (d10519 v h) (neg2 b68) (neg2 b7) b32 (neg2 b6) (neg2 b42) (neg2 b48)
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b46 : v 46 := u5x4 h.g35.c6537 (neg2 b50) b4 b32 b82
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d10521 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b32 : ¬ v 32 := u7x0 (d10518 v h) b71 (neg2 b34) (neg2 b6) b85 (neg2 b36) (neg2 b29)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b57 : v 57 := u13x0 (d10520 v h) b61 b32 b71 b43 (neg2 b6) (neg2 b78) b35 (neg2 b42) b85 b49 b5 (neg2 b48)
  have b76 : v 76 := u5x2 h.g29.c4767 (neg2 b57) b1 (neg2 b78) b43
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d10522 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u8x0 (d10510 v h) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : v 34 := u9x0 (d10515 v h) (neg2 b6) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : v 71 := u11x0 (d10521 v h) (neg2 b34) (neg2 b6) (neg2 b78) (neg2 b42) b85 b49 (neg2 b36) (neg2 b29) b5 (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g28.c4749 b43 (neg2 b71) (neg2 b78)
  have b63 : ¬ v 63 := u4x0 h.g30.c4938 b43 (neg2 b71) (neg2 b78)
  have b90 : v 90 := u5x1 (d10516 v h) (neg2 b71) b43 (neg2 b78) b49
  exact u5x5 h.g22.c3952 (neg2 b90) b41 b56 b63 b70

theorem d10523 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 90 ∨ v 89 ∨ v 6 ∨ ¬ v 78 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b71 : ¬ v 71 := u5x0 (d10516 v h) b90 b43 (neg2 b78) b49
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  exact u5x5 h.g39.c7210 (neg2 b57) b5 b33 b83 b90

theorem d10524 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 89 ∨ ¬ v 48 ∨ v 6 ∨ ¬ v 78 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u11x0 (d10523 v h) b90 b89 b6 (neg2 b78) b85 b49 (neg2 b36) (neg2 b29) b5 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u5x5 (d10516 v h) (neg2 b71) b90 b43 (neg2 b78) b49

theorem d10525 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b78 : v 78 := u8x0 (d10510 v h) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10522 v h) (neg2 b42) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  exact u10x10 (d10524 v h) b90 b89 (neg2 b48) b6 (neg2 b78) b85 b49 (neg2 b36) (neg2 b29) b5

theorem d10526 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 90 ∨ v 34 ∨ v 55 ∨ v 40 ∨ ¬ v 71 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b61 : v 61 := u5x3 h.g4.c541 (neg2 b71) b1 b5 b68
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  exact u5x5 h.g36.c6814 (neg2 b61) b32 b76 b83 b90

theorem d10527 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 ∨ ¬ v 71 ∨ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  exact u5x5 h.g24.c4116 (neg2 b71) b43 b54 b61 b49

theorem d10528 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 89 ∨ ¬ v 7 ∨ ¬ v 50 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u5x5 h.g35.c6523 (neg2 b50) b4 b75 b39 b89

theorem d10529 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 82 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 40 ∨ v 78 ∨ v 42 ∨ v 85 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b62 : ¬ v 62 := u4x2 h.g20.c3624 b39 b40 b42
  have b69 : ¬ v 69 := u4x0 h.g38.c7056 b39 b32 b46
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d10530 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 78 ∨ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b35 : v 35 := u5x0 (d10527 v h) b43 (neg2 b71) b42 b49
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b82 : v 82 := u5x3 h.g27.c4575 (neg2 b50) b1 b75 b43
  have b7 : v 7 := u5x1 h.g46.c8172 (neg2 b50) b75 b42 b49
  have b32 : v 32 := u10x0 (d10529 v h) (neg2 b82) (neg2 b41) (neg2 b6) b40 b78 b42 b85 b5 (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u5x5 h.g35.c6525 (neg2 b50) b4 b75 b39 b46

theorem d10531 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 78 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u7x0 (d10525 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b41 : v 41 := u11x0 (d10526 v h) b90 b34 b55 b40 (neg2 b71) b42 (neg2 b36) (neg2 b29) b5 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u11x0 (d10530 v h) (neg2 b41) (neg2 b6) b78 b42 b85 b49 (neg2 b36) (neg2 b29) b5 (neg2 b48)
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b68 : v 68 := u5x1 (d10391 v h) (neg2 b57) b78 b5 b70
  exact u4x4 h.g17.c3284 (neg2 b83) b34 b55 (neg2 b68)

theorem d10532 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u7x0 (d10525 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b34 : v 34 := u8x0 (d10531 v h) b78 b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  exact u5x5 h.g39.c7200 (neg2 b57) b5 b76 b40 b47

theorem d10533 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 71 ∨ v 34 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u7x0 (d10532 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10525 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b43 : v 43 := u5x2 (d10516 v h) (neg2 b71) b90 (neg2 b78) b49
  have b57 : ¬ v 57 := u5x0 h.g29.c4774 b1 (neg2 b71) (neg2 b78) b90
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4585 b1 (neg2 b71) (neg2 b78) b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b40 : v 40 := u11x4 (d10526 v h) b41 b90 b34 b55 (neg2 b71) b42 (neg2 b36) (neg2 b29) b5 b70
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  have b12 : ¬ v 12 := u4x2 h.g1.c193 (neg2 b8) (neg2 b36) (neg2 b40)
  have b79 : ¬ v 79 := u6x0 (d9532 v h) (neg2 b8) b62 (neg2 b22) b55 (neg2 b29)
  exact u4x4 h.g38.c7131 b12 b33 b79 b47

theorem d10534 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 34 ∨ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  exact u4x4 h.g38.c7099 b5 (neg2 b75) b40 b85

theorem d10535 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 7 ∨ v 71 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10536 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 89 ∨ v 71 ∨ v 90 ∨ v 34 ∨ ¬ v 78 ∨ v 42 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b43 : v 43 := u5x1 h.g25.c4305 (neg2 b78) b55 b62 b49
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b35 : v 35 := u4x1 h.g19.c3519 (neg2 b91) b33 b34
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b32 : ¬ v 32 := u7x0 (d10535 v h) (neg2 b35) (neg2 b7) b71 b85 (neg2 b36) (neg2 b29)
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  have b39 : v 39 := u5x3 h.g36.c6820 (neg2 b61) b32 b76 b90
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d10537 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u7x0 (d10532 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10525 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b90 : ¬ v 90 := u9x0 (d10534 v h) b34 b42 b85 b49 (neg2 b36) (neg2 b29) b5 b70
  have b71 : ¬ v 71 := u9x1 (d10533 v h) b90 b34 b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b41 : v 41 := u12x0 (d10536 v h) b89 b71 b90 b34 (neg2 b78) b42 b85 b49 (neg2 b36) (neg2 b29) b5
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b76 : v 76 := u5x2 h.g29.c4767 (neg2 b57) b1 (neg2 b78) b43
  have b83 : v 83 := u5x3 h.g39.c7210 (neg2 b57) b5 b33 b90
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b68 : ¬ v 68 := u4x3 h.g17.c3302 (neg2 b83) b34 b33
  have b32 : ¬ v 32 := u7x0 (d10535 v h) (neg2 b35) (neg2 b7) b71 b85 (neg2 b36) (neg2 b29)
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  exact u5x5 h.g30.c5037 (neg2 b67) b22 b77 (neg2 b78) b43

theorem d10538 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 43 ∨ v 41 ∨ ¬ v 78 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : v 90 := u5x1 (d10516 v h) (neg2 b71) b43 (neg2 b78) b49
  have b56 : ¬ v 56 := u4x0 h.g28.c4749 b43 (neg2 b71) (neg2 b78)
  exact u4x4 h.g22.c3958 (neg2 b90) b41 b56 b70

theorem d10539 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b42 : ¬ v 42 := u7x0 (d10525 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b78 : v 78 := u7x0 (d10532 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b34 : v 34 := u7x0 (d10537 v h) b85 b49 (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10538 v h) b43 b41 (neg2 b78) b49 b70
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  exact u5x5 h.g25.c4305 (neg2 b78) b43 b55 b62 b49

theorem d10540 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 55 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  exact u4x4 h.g44.c7837 (neg2 b55) b41 b34 b89

theorem d10541 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10539 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b33 : v 33 := u4x2 h.g17.c3303 (neg2 b83) b34 b35
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  exact u5x5 h.g40.c7339 (neg2 b62) b40 (neg2 b75) (neg2 b82) b90

theorem d10542 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 75 ∨ v 89 ∨ ¬ v 50 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u5x5 h.g35.c6523 (neg2 b50) b4 b75 b39 b89

theorem d10543 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 40 ∨ ¬ v 68 ∨ ¬ v 62 ∨ v 90 ∨ ¬ v 47 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u4x1 h.g37.c6865 (neg2 b62) b32 b90
  have b46 : v 46 := u4x3 h.g37.c7023 (neg2 b68) b32 b84
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d10544 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 74 ∨ ¬ v 91 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u4x0 h.g46.c8138 b74 b81 (neg2 b91)
  have b22 : v 22 := u4x0 h.g27.c4548 b74 b81 b43
  exact u4x4 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28) (neg2 b42)

theorem d10545 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10541 v h) (neg2 b42) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b85 : v 85 := u6x0 (d10539 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b54 : v 54 := u5x2 h.g24.c4119 (neg2 b71) b43 (neg2 b63) b49
  have b82 : v 82 := u5x3 h.g27.c4583 (neg2 b50) b1 (neg2 b71) (neg2 b85)
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b40 : v 40 := u4x1 h.g40.c7351 (neg2 b62) b33 b90
  have b32 : v 32 := u7x0 (d10543 v h) (neg2 b40) (neg2 b68) (neg2 b62) b90 (neg2 b47) b84
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b88 : ¬ v 88 := u5x0 h.g22.c3904 b39 b56 b41 b70
  have b26 : v 26 := u4x0 h.g39.c7168 b74 (neg2 b82) b88
  have b27 : v 27 := u4x0 h.g43.c7657 b74 b41 b88
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d10546 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 54 ∨ ¬ v 75 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 47 ∨ ¬ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  exact u5x5 h.g13.c2577 (neg2 b75) b26 b54 b61 b28

theorem d10548 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 82 ∨ ¬ v 40 ∨ v 33 ∨ v 90 ∨ v 56 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  have b26 : v 26 := u5x1 h.g40.c7294 (neg2 b60) b33 (neg2 b82) b90
  exact u4x4 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26) (neg2 b40)

theorem d10549 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d10550 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 27 ∨ v 28 ∨ ¬ v 60 ∨ v 33 ∨ v 90 ∨ ¬ v 50 ∨ v 56 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  have b82 : ¬ v 82 := u9x1 (d10548 v h) (neg2 b60) (neg2 b40) b33 b90 b56 (neg2 b85) (neg2 b36) b70
  have b26 : ¬ v 26 := u4x2 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b40)
  have b75 : v 75 := u5x2 h.g27.c4574 (neg2 b50) b1 b82 (neg2 b85)
  exact u4x4 h.g13.c2601 (neg2 b75) b26 b27 b28

theorem d10551 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10539 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b34 : v 34 := u7x0 (d10541 v h) (neg2 b42) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b71 : ¬ v 71 := u7x0 (d10545 v h) (neg2 b42) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b88 : ¬ v 88 := u7x0 (d10075 v h) b56 b27 (neg2 b22) b41 (neg2 b36) b70
  have b53 : ¬ v 53 := u4x2 h.g14.c2808 (neg2 b83) b27 b28
  have b40 : ¬ v 40 := u11x0 (d10550 v h) b27 b28 (neg2 b60) b33 b90 (neg2 b50) b56 (neg2 b85) (neg2 b36) b70
  have b26 : v 26 := u5x1 h.g40.c7297 (neg2 b60) b33 b40 b90
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b74 : v 74 := u4x1 h.g43.c7657 b27 b41 b88
  have b46 : v 46 := u4x0 h.g23.c4092 b53 (neg2 b63) b49
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b46) (neg2 b26) (neg2 b47)
  exact u5x5 h.g36.c6799 (neg2 b60) b25 (neg2 b74) (neg2 b81) b90

theorem d10552 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ ¬ v 76 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  exact u4x4 h.g21.c3771 (neg2 b76) b41 b54 b42

theorem d10553 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 40 ∨ v 43 ∨ v 34 ∨ v 77 ∨ ¬ v 63 ∨ ¬ v 85 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : v 83 := u5x3 h.g30.c4934 (neg2 b63) b43 (neg2 b71) (neg2 b85)
  have b54 : v 54 := u5x2 h.g24.c4119 (neg2 b71) b43 (neg2 b63) b49
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  exact u4x4 h.g41.c7523 (neg2 b69) b40 b77 (neg2 b89)

theorem d10554 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 47 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d10555 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 32 ∨ v 78 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d10556 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 78 ∨ v 89 ∨ ¬ v 50 ∨ ¬ v 41 ∨ ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u6x0 (d10555 v h) b32 b78 (neg2 b41) (neg2 b6) (neg2 b48)
  have b4 : v 4 := u5x1 h.g35.c6541 (neg2 b50) b32 b39 b89
  have b46 : v 46 := u4x1 h.g37.c6894 (neg2 b63) b32 b39
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d10557 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 90 ∨ v 89 ∨ ¬ v 7 ∨ v 71 ∨ v 40 ∨ ¬ v 50 ∨ ¬ v 47 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u8x5 (d10528 v h) (neg2 b32) b89 (neg2 b7) (neg2 b50) (neg2 b35) (neg2 b36) (neg2 b29)
  have b33 : ¬ v 33 := u8x1 (d10554 v h) (neg2 b32) (neg2 b7) b71 (neg2 b47) (neg2 b35) (neg2 b36) (neg2 b29)
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  exact u4x4 h.g40.c7324 (neg2 b61) b33 b40 b90

theorem d10558 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 89 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 56 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u12x0 (d10557 v h) b90 b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) (neg2 b35) b42 (neg2 b36) (neg2 b29)
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b78 : v 78 := u8x1 (d10556 v h) b32 b89 (neg2 b50) (neg2 b41) (neg2 b63) (neg2 b6) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b26 : v 26 := u4x0 h.g39.c7180 (neg2 b75) b40 b88
  have b83 : v 83 := u4x2 h.g36.c6832 (neg2 b61) b32 b90
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  exact u4x4 h.g43.c7672 b27 b34 (neg2 b83) b88

theorem d10559 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 7 ∨ ¬ v 48 ∨ v 71 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 56 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b90 : v 90 := u17x0 (d10558 v h) b89 (neg2 b7) b71 (neg2 b50) (neg2 b47) b56 (neg2 b41) b34 (neg2 b35) b42 (neg2 b63) (neg2 b6) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  exact u4x4 h.g18.c3472 (neg2 b90) b34 b56 b70

theorem d10560 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10539 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b42 : ¬ v 42 := u6x0 (d10551 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b77 : ¬ v 77 := u4x2 h.g49.c8532 (neg2 b63) b49 b42
  have b35 : v 35 := u4x2 h.g49.c8541 (neg2 b63) b49 b42
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b41 : v 41 := u7x0 (d10552 v h) b34 (neg2 b76) b42 (neg2 b36) (neg2 b29) b70
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10553 v h) b40 b43 b34 b77 (neg2 b63) (neg2 b85) b49
  have b7 : v 7 := u4x0 h.g45.c8064 b71 b42 b49
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  exact u16x16 (d10559 v h) b89 (neg2 b7) (neg2 b48) b71 (neg2 b50) (neg2 b47) b56 (neg2 b41) b34 (neg2 b35) b42 (neg2 b63) (neg2 b6) (neg2 b36) (neg2 b29) b70

theorem d10561 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b85 : v 85 := u6x0 (d10539 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b42 : ¬ v 42 := u6x0 (d10551 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b35 : v 35 := u4x2 h.g49.c8541 (neg2 b63) b49 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b34 : v 34 := u6x0 (d10560 v h) b49 (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b40 : v 40 := u4x2 h.g21.c3789 (neg2 b76) b41 b42
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b82 : v 82 := u5x3 h.g27.c4583 (neg2 b50) b1 (neg2 b71) (neg2 b85)
  exact u4x4 h.g40.c7321 (neg2 b61) b33 (neg2 b82) b90

theorem d10562 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 57 ∨ ¬ v 78 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x0 h.g30.c4965 b1 (neg2 b71) (neg2 b78) b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4587 b1 (neg2 b71) (neg2 b78) b43
  exact u4x4 h.g22.c4006 b43 b50 b57 b64

theorem d10563 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b71 : ¬ v 71 := u4x0 (d10562 v h) b57 (neg2 b78) b43
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b47 : v 47 := u8x0 (d10071 v h) b71 (neg2 b29) b43 b84 b57 (neg2 b36) b5
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d10564 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 71 ∨ v 35 ∨ v 43 ∨ v 85 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  exact u4x4 (d10562 v h) (neg2 b71) b57 (neg2 b78) b43

theorem d10565 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 64 ∨ ¬ v 71 ∨ ¬ v 34 ∨ v 43 ∨ v 85 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u4x2 (d10562 v h) (neg2 b71) b57 b43
  have b47 : v 47 := u4x1 h.g23.c4024 b43 b57 b64
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d10566 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10563 v h) (neg2 b42) b85 (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b7 : v 7 := u6x0 (d10564 v h) (neg2 b71) b35 b43 b85 b5
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b57 : v 57 := u8x0 (d10565 v h) b64 (neg2 b71) (neg2 b34) b43 b85 b5 (neg2 b48)
  have b78 : ¬ v 78 := u5x3 h.g29.c4767 (neg2 b57) b1 b76 b43
  have b40 : v 40 := u5x3 h.g39.c7198 (neg2 b57) b5 b76 b90
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10567 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b71 : ¬ v 71 := u7x0 (d10566 v h) (neg2 b42) b85 (neg2 b36) b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  exact u8x8 (d10071 v h) b47 b71 (neg2 b29) b43 b84 b57 (neg2 b36) b5

theorem d10568 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d10569 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 71 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b78 : ¬ v 78 := u4x2 (d10562 v h) (neg2 b71) b57 b43
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b64 : ¬ v 64 := u5x0 h.g40.c7389 b5 b77 b40 b47
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d10570 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 90 ∨ ¬ v 71 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4774 b1 (neg2 b71) (neg2 b78) b90
  exact u4x4 (d10562 v h) (neg2 b71) b57 (neg2 b78) b43

theorem d10571 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 85 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u6x0 (d10567 v h) b85 (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u7x0 (d10568 v h) b42 b85 (neg2 b49) (neg2 b36) (neg2 b29) (neg2 b48)
  have b7 : v 7 := u9x0 (d10569 v h) (neg2 b71) b43 b42 b85 (neg2 b49) (neg2 b36) (neg2 b29) b5
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b78 : ¬ v 78 := u4x0 (d10570 v h) b90 (neg2 b71) b43
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u8x0 (d10565 v h) b64 (neg2 b71) (neg2 b34) b43 b85 b5 (neg2 b48)
  exact u5x5 h.g39.c7200 (neg2 b57) b5 b76 b40 b47

theorem d10572 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b42 : ¬ v 42 := u6x0 (d10567 v h) b85 (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u7x0 (d10568 v h) b42 b85 (neg2 b49) (neg2 b36) (neg2 b29) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10571 v h) b85 (neg2 b36) b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b57 : ¬ v 57 := u5x0 h.g39.c7210 b5 b33 b83 b90
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d10573 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 83 ∨ v 35 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  exact u4x4 h.g17.c3285 (neg2 b83) b34 b55 b35

theorem d10574 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 34 ∨ ¬ v 61 ∨ ¬ v 71 ∨ v 35 ∨ v 41 ∨ v 43 ∨ v 57 ∨ ¬ v 85 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  have b33 : v 33 := u4x1 h.g40.c7324 (neg2 b61) b40 b90
  have b64 : ¬ v 64 := u5x0 h.g30.c4961 b1 (neg2 b71) b84 (neg2 b85)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d10575 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 42 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b78 : ¬ v 78 := u5x3 h.g30.c4937 (neg2 b63) b43 (neg2 b71) (neg2 b85)
  have b83 : v 83 := u5x3 h.g30.c4934 (neg2 b63) b43 (neg2 b71) (neg2 b85)
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b34 : v 34 := u7x0 (d10573 v h) (neg2 b83) b35 b41 (neg2 b36) (neg2 b29) b70
  have b40 : v 40 := u11x0 (d10574 v h) (neg2 b34) (neg2 b61) (neg2 b71) b35 b41 b43 b57 (neg2 b85) b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  exact u4x4 h.g38.c7104 b5 b33 b78 b47

theorem d10576 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 41 ∨ v 43 ∨ v 7 ∨ ¬ v 63 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b76 : v 76 := u5x2 h.g30.c4925 (neg2 b63) b43 b83 (neg2 b85)
  have b69 : ¬ v 69 := u4x3 h.g21.c3770 (neg2 b76) b41 b54
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b78 : ¬ v 78 := u5x0 h.g25.c4306 b43 b55 (neg2 b63) b69
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  exact u4x4 h.g46.c8075 b7 b35 b78 (neg2 b91)

theorem d10577 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 42 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b34 : v 34 := u10x0 (d10576 v h) b35 b41 b43 b7 (neg2 b63) (neg2 b85) (neg2 b36) (neg2 b29) b70
  have b71 : ¬ v 71 := u6x0 (d10575 v h) (neg2 b42) (neg2 b36) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b64 : ¬ v 64 := u5x0 h.g41.c7405 b5 b33 b40 b91
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b50 : v 50 := u4x1 h.g22.c4006 b43 b57 b64
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b82 : v 82 := u5x3 h.g47.c8182 (neg2 b50) b7 b35 b89
  exact u4x4 h.g6.c840 (neg2 b82) b5 b62 b7

theorem d10578 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 62 ∨ ¬ v 34 ∨ v 71 ∨ v 41 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d10579 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b71 : ¬ v 71 := u6x0 (d10575 v h) (neg2 b42) (neg2 b36) b5 b70 (neg2 b48)
  have b34 : v 34 := u10x0 (d10576 v h) b35 b41 b43 b7 (neg2 b63) (neg2 b85) (neg2 b36) (neg2 b29) b70
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b78 : v 78 := u6x0 (d10577 v h) (neg2 b42) (neg2 b36) b5 b70 (neg2 b48)
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b40 : v 40 := u8x0 (d10578 v h) (neg2 b62) (neg2 b34) b71 b41 b5 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  exact u5x5 h.g30.c4955 (neg2 b64) b1 b77 (neg2 b78) (neg2 b85)

theorem d10580 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ ¬ v 63 ∨ ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b45 : v 45 := u4x1 h.g34.c6222 (neg2 b63) b76 b83
  have b47 : v 47 := u4x1 h.g40.c7356 (neg2 b63) b76 b83
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u4x4 h.g16.c3114 b31 b33 b34 b35

theorem d10581 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 83 ∨ ¬ v 71 ∨ v 34 ∨ v 43 ∨ v 42 ∨ v 7 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  exact u5x5 h.g24.c4117 (neg2 b71) b43 b54 (neg2 b63) b68

theorem d10582 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 83 ∨ ¬ v 71 ∨ v 34 ∨ v 43 ∨ ¬ v 63 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b68 : v 68 := u5x4 h.g24.c4117 (neg2 b71) b43 b54 (neg2 b63)
  exact u4x4 h.g17.c3284 (neg2 b83) b34 b55 (neg2 b68)

theorem d10583 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 83 ∨ v 78 ∨ ¬ v 71 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 63 ∨ v 57 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b68 : v 68 := u5x4 h.g24.c4135 (neg2 b71) b43 b47 (neg2 b63)
  have b84 : v 84 := u5x3 h.g30.c4962 (neg2 b64) b1 (neg2 b71) b43
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  have b91 : v 91 := u4x3 h.g45.c7996 (neg2 b68) b34 (neg2 b83)
  exact u5x5 h.g47.c8303 (neg2 b55) b42 b75 (neg2 b84) (neg2 b91)

theorem d10584 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 34 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b78 : ¬ v 78 := u5x3 h.g30.c4937 (neg2 b63) b43 (neg2 b71) (neg2 b85)
  have b83 : v 83 := u5x3 h.g30.c4934 (neg2 b63) b43 (neg2 b71) (neg2 b85)
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b35 : v 35 := u8x0 (d10581 v h) (neg2 b83) (neg2 b71) b34 b43 b42 b7 (neg2 b63)
  have b41 : v 41 := u9x0 (d10582 v h) (neg2 b83) (neg2 b71) b34 b43 (neg2 b63) (neg2 b36) (neg2 b29) b70
  have b47 : v 47 := u10x0 (d10583 v h) (neg2 b83) b78 (neg2 b71) b34 b43 b42 (neg2 b63) b57 b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u4x4 h.g40.c7324 (neg2 b61) b33 b40 b90

theorem d10585 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 91 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 63 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  exact u4x4 h.g17.c3283 (neg2 b83) b34 b55 b69

theorem d10586 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 35 ∨ ¬ v 41 ∨ v 91 ∨ v 34 ∨ v 43 ∨ v 42 ∨ v 7 ∨ ¬ v 63 ∨ v 57 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b50 : ¬ v 50 := u5x0 h.g47.c8188 b7 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b76 : v 76 := u5x2 h.g30.c4925 (neg2 b63) b43 b83 (neg2 b85)
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  exact u7x7 (d9323 v h) b50 b57 (neg2 b63) b43 (neg2 b48) b22 (neg2 b27)

theorem d10587 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 71 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b40 : v 40 := u4x2 h.g38.c7091 b5 b71 (neg2 b89)
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10588 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 34 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10584 v h) b34 (neg2 b36) b5 b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b41 : v 41 := u9x0 (d10585 v h) b91 b34 b43 b42 (neg2 b63) (neg2 b36) (neg2 b29) b70
  have b89 : ¬ v 89 := u7x0 (d10587 v h) b71 b34 (neg2 b36) (neg2 b29) b5 b70
  have b35 : v 35 := u13x1 (d10586 v h) b89 (neg2 b41) b91 b34 b43 b42 b7 (neg2 b63) b57 (neg2 b85) (neg2 b36) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b64 : ¬ v 64 := u5x0 h.g41.c7405 b5 b33 b40 b91
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b50 : v 50 := u4x1 h.g22.c4006 b43 b57 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  exact u5x5 h.g27.c4575 (neg2 b50) b1 b75 b82 b43

theorem d10589 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b71 : ¬ v 71 := u6x0 (d10584 v h) b34 (neg2 b36) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10587 v h) b71 b34 (neg2 b36) (neg2 b29) b5 b70
  have b47 : ¬ v 47 := u6x0 (d10588 v h) b34 (neg2 b36) b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b76 : v 76 := u5x2 h.g30.c4928 (neg2 b63) b43 (neg2 b78) (neg2 b85)
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b77 : v 77 := u5x2 h.g30.c4955 (neg2 b64) b1 (neg2 b78) (neg2 b85)
  have b54 : ¬ v 54 := u5x0 h.g43.c7795 b34 (neg2 b76) b82 b89
  exact u4x4 h.g21.c3795 (neg2 b77) b42 b54 (neg2 b62)

theorem d10590 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b34 : v 34 := u5x0 (d10589 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b40 : v 40 := u11x0 (d10574 v h) (neg2 b34) (neg2 b61) (neg2 b71) b35 b41 b43 b57 (neg2 b85) b70 (neg2 b48)
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b82 : ¬ v 82 := u5x0 h.g16.c3255 b33 b55 (neg2 b61) b35
  exact u5x5 h.g28.c4745 (neg2 b56) b43 (neg2 b71) b82 (neg2 b85)

theorem d10591 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b34 : v 34 := u5x0 (d10589 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u5x0 (d10590 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g47.c8188 b7 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b75 : ¬ v 75 := u4x0 h.g5.c651 b5 b61 b7
  have b84 : v 84 := u5x3 h.g30.c4951 (neg2 b64) b1 b77 b91
  have b82 : ¬ v 82 := u5x3 h.g41.c7402 (neg2 b64) b5 b33 b91
  have b56 : ¬ v 56 := u5x0 h.g28.c4736 b43 b75 b82 (neg2 b85)
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  exact u4x4 h.g49.c8512 (neg2 b62) b42 b35 b90

theorem d10592 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b49 : v 49 := u5x0 (d10561 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10572 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b42 : ¬ v 42 := u5x0 (d10579 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d10580 v h) b42 (neg2 b63) (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b34 : v 34 := u5x0 (d10589 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b78 : v 78 := u5x0 (d10591 v h) (neg2 b36) b5 b70 (neg2 b48)
  have b76 : v 76 := u5x2 h.g30.c4928 (neg2 b63) b43 (neg2 b78) (neg2 b85)
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  exact u5x5 h.g25.c4306 (neg2 b78) b43 b55 (neg2 b63) b69

theorem d10593 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 75 ∨ v 35 ∨ v 41 ∨ ¬ v 71 ∨ v 49 ∨ v 34 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4579 b1 b75 b36 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  exact u5x5 h.g4.c542 (neg2 b71) b1 b5 b61 (neg2 b64)

theorem d10595 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 35 ∨ v 41 ∨ ¬ v 71 ∨ v 49 ∨ v 34 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b75 : v 75 := u9x1 (d10593 v h) b89 b35 b41 (neg2 b71) b49 b34 b36 b5
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b61 : v 61 := u4x2 h.g5.c650 (neg2 b75) b5 (neg2 b64)
  exact u4x4 h.g48.c8481 (neg2 b61) b35 b83 b49

theorem d10596 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 41 ∨ ¬ v 71 ∨ v 49 ∨ v 34 ∨ ¬ v 43 ∨ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : v 89 := u8x0 (d10595 v h) b35 b41 (neg2 b71) b49 b34 b36 b5
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b77 : ¬ v 77 := u4x0 h.g25.c4299 b49 b47 (neg2 b63)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  exact u5x5 h.g40.c7383 (neg2 b64) b5 b77 b84 b47

theorem d10597 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 35 ∨ v 41 ∨ ¬ v 71 ∨ v 49 ∨ v 85 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b78 : ¬ v 78 := u5x0 h.g6.c713 b1 b55 b62 (neg2 b64)
  have b91 : v 91 := u5x4 h.g30.c4966 (neg2 b64) b1 (neg2 b71) b36
  have b82 : ¬ v 82 := u5x0 h.g6.c821 b5 b55 b62 (neg2 b64)
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b56 : ¬ v 56 := u5x0 h.g47.c8327 b49 b75 b82 (neg2 b91)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b88 : ¬ v 88 := u5x0 h.g22.c3922 b39 b40 b41 b70
  have b28 : v 28 := u5x1 h.g15.c3007 (neg2 b91) b56 b63 b70
  have b22 : v 22 := u4x0 h.g27.c4561 (neg2 b71) b36 b88
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d10598 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 63 ∨ ¬ v 35 ∨ v 41 ∨ v 49 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b77 : ¬ v 77 := u4x0 h.g25.c4299 b49 b47 (neg2 b63)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  exact u5x5 h.g40.c7389 (neg2 b64) b5 b77 b40 b47

theorem d10599 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 62 ∨ v 41 ∨ ¬ v 71 ∨ v 85 ∨ v 34 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  exact u4x4 h.g19.c3526 b36 b50 b41 b64

theorem d10600 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 71 ∨ v 49 ∨ v 85 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u10x0 (d10596 v h) b41 (neg2 b71) b49 b34 (neg2 b43) b36 (neg2 b29) b5 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b33 : v 33 := u9x0 (d10599 v h) b62 b41 (neg2 b71) b85 b34 b36 b5 b70
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b63 : ¬ v 63 := u10x1 (d10598 v h) (neg2 b33) (neg2 b35) b41 b49 (neg2 b43) (neg2 b42) b36 (neg2 b29) b5
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b77 : v 77 := u5x2 h.g40.c7389 (neg2 b64) b5 b40 b47
  have b7 : ¬ v 7 := u13x1 (d10597 v h) b63 b62 (neg2 b35) b41 (neg2 b71) b49 b85 (neg2 b42) b36 (neg2 b29) b5 b70
  have b55 : ¬ v 55 := u5x0 h.g44.c7831 b41 b34 b82 b89
  have b78 : ¬ v 78 := u5x0 h.g6.c713 b1 b55 b62 (neg2 b64)
  exact u4x4 h.g45.c8067 b7 (neg2 b77) b78 b49

theorem d10603 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 50 ∨ ¬ v 71 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b57 : ¬ v 57 := u5x0 h.g29.c4777 b1 (neg2 b71) b36 b90
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d10604 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b6 : v 6 := u6x0 (d10603 v h) b50 (neg2 b71) b36 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b64 : v 64 := u4x3 h.g19.c3520 b36 b50 b57
  exact u5x5 h.g30.c4966 (neg2 b64) b1 (neg2 b71) b36 b91

theorem d10605 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 71 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b50 : v 50 := u6x1 (d10603 v h) b6 (neg2 b71) b36 b5 b70
  exact u5x5 h.g27.c4588 (neg2 b50) b1 (neg2 b71) b36 b89

theorem d10606 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 41 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  exact u4x4 h.g38.c7108 b5 b33 b40 b85

theorem d10607 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b41 : v 41 := u11x0 (d10600 v h) (neg2 b71) b49 b85 b34 (neg2 b43) (neg2 b42) b36 (neg2 b29) b5 b70
  have b63 : v 63 := u7x0 (d10604 v h) (neg2 b41) (neg2 b71) (neg2 b42) b36 b5 b70
  have b6 : v 6 := u5x0 (d10605 v h) (neg2 b71) b36 b5 b70
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d10608 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 63 ∨ v 41 ∨ v 82 ∨ ¬ v 78 ∨ v 49 ∨ v 34 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b76 : ¬ v 76 := u5x0 h.g21.c3763 b41 b54 b61 b68
  have b62 : v 62 := u5x3 h.g6.c730 (neg2 b78) b1 b5 b69
  exact u4x4 h.g29.c4903 (neg2 b62) b36 b76 b90

theorem d10609 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 7 ∨ ¬ v 35 ∨ v 71 ∨ v 85 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10610 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 76 ∨ v 68 ∨ v 32 ∨ ¬ v 7 ∨ v 90 ∨ v 89 ∨ v 82 ∨ ¬ v 42 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : v 75 := u5x2 h.g27.c4579 (neg2 b50) b1 b36 b89
  have b4 : v 4 := u5x1 h.g35.c6535 (neg2 b50) b32 b82 b89
  have b61 : v 61 := u5x3 h.g5.c640 (neg2 b75) b5 (neg2 b50) b68
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u5x5 h.g36.c6820 (neg2 b61) b32 b76 b39 b90

theorem d10611 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 33 ∨ ¬ v 35 ∨ v 54 ∨ v 55 ∨ v 63 ∨ v 41 ∨ ¬ v 78 ∨ v 71 ∨ v 85 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  exact u5x5 h.g13.c2658 (neg2 b78) b22 b55 b62 b28

theorem d10612 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 41 ∨ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u8x0 (d10607 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b35 : v 35 := u10x0 (d10608 v h) b63 b41 b82 (neg2 b78) b49 b34 b36 b5 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b7 : ¬ v 7 := u16x0 (d10611 v h) b33 (neg2 b35) b54 b55 b63 b41 (neg2 b78) b71 b85 b34 (neg2 b43) (neg2 b42) b36 b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d10613 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 63 ∨ v 41 ∨ v 82 ∨ v 49 ∨ v 34 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b77 : ¬ v 77 := u4x0 h.g25.c4281 b49 b54 (neg2 b63)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b64 : ¬ v 64 := u5x0 h.g40.c7381 b5 b77 b84 b91
  exact u4x4 h.g19.c3535 b36 (neg2 b55) b41 b64

theorem d10614 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 35 ∨ v 41 ∨ v 71 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b88 : ¬ v 88 := u5x0 h.g18.c3436 b32 b33 b34 b70
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b57 : ¬ v 57 := u5x0 h.g29.c4768 b1 b76 b36 b90
  have b50 : ¬ v 50 := u11x0 (d10610 v h) b76 b68 b32 (neg2 b7) b90 b89 b82 (neg2 b42) b36 b5
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  exact u4x4 h.g12.c2387 b22 b50 b57 (neg2 b67)

theorem d10615 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u8x0 (d10607 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b63 : v 63 := u9x0 (d10612 v h) b41 b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b35 : v 35 := u9x0 (d10613 v h) (neg2 b63) b41 b82 b49 b34 b36 b5 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b7 : ¬ v 7 := u10x0 (d10614 v h) (neg2 b35) b41 b71 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b30 : v 30 := u4x0 h.g15.c3086 b33 b34 (neg2 b68)
  have b38 : ¬ v 38 := u4x1 h.g3.c393 (neg2 b31) (neg2 b35) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b37 : ¬ v 37 := u4x1 h.g3.c389 (neg2 b30) (neg2 b35) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d10616 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 91 ∨ v 35 ∨ v 54 ∨ v 71 ∨ v 49 ∨ v 85 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  exact u4x4 h.g25.c4278 (neg2 b77) b49 b54 b61

theorem d10617 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 63 ∨ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10607 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b41 : v 41 := u8x0 (d10615 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b6 : v 6 := u9x0 (d10616 v h) b91 b35 b54 b71 b49 b85 b36 b5
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u6x5 (d8993 v h) (neg2 b41) (neg2 b48) (neg2 b42) b71 (neg2 b6)
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d10618 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 90 ∨ v 33 ∨ v 89 ∨ v 71 ∨ v 85 ∨ v 34 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b57 : ¬ v 57 := u5x0 h.g39.c7210 b5 b33 b83 b90
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d10619 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b41 : v 41 := u8x0 (d10615 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10607 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b35 : v 35 := u9x0 (d10617 v h) b63 b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b6 : v 6 := u9x0 (d10618 v h) b90 b33 b89 b71 b85 b34 b36 b5
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u6x5 (d8993 v h) (neg2 b41) (neg2 b48) (neg2 b42) b71 (neg2 b6)
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u5x0 h.g40.c7401 b5 b33 b84 b47
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c355 (neg2 b40) (neg2 b27) (neg2 b41)
  exact u4x4 h.g12.c2404 b22 b26 b57 b64

theorem d10620 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b71 : ¬ v 71 := u8x0 (d10607 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b41 : v 41 := u8x0 (d10615 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b63 : v 63 := u8x0 (d10619 v h) b49 b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b3 : v 3 := u4x0 h.g33.c5812 b31 b38 b85
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d10621 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 62 ∨ v 41 ∨ v 34 ∨ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  exact u5x5 h.g20.c3634 (neg2 b71) b36 b54 b41 b68

theorem d10622 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 82 ∨ ¬ v 62 ∨ v 57 ∨ v 7 ∨ v 41 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d10623 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 63 ∨ v 47 ∨ v 82 ∨ v 84 ∨ v 7 ∨ v 35 ∨ v 41 ∨ v 34 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b77 : v 77 := u5x2 h.g40.c7383 (neg2 b64) b5 b84 b47
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b91 : ¬ v 91 := u5x4 h.g48.c8471 (neg2 b61) b35 (neg2 b77) b83
  exact u4x4 h.g45.c7999 (neg2 b68) b34 b41 b91

theorem d10624 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 49 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d10625 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 76 ∨ v 45 ∨ ¬ v 63 ∨ v 47 ∨ v 35 ∨ v 41 ∨ ¬ v 49 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : v 66 := u4x3 h.g23.c4081 b45 b47 (neg2 b63)
  have b69 : ¬ v 69 := u4x3 h.g21.c3770 (neg2 b76) b41 b54
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b20 : v 20 := u4x1 h.g11.c1961 (neg2 b76) b54 (neg2 b66)
  have b80 : ¬ v 80 := u5x0 h.g25.c4378 b45 b47 (neg2 b63) b69
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b21 : ¬ v 21 := u4x2 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b49)
  exact u4x4 h.g46.c8129 b21 b35 b80 (neg2 b91)

theorem d10626 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 45 ∨ ¬ v 33 ∨ ¬ v 40 ∨ v 71 ∨ v 35 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : v 30 := u4x0 h.g15.c3078 (neg2 b54) b34 b35
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b37 : ¬ v 37 := u4x1 h.g3.c387 (neg2 b30) (neg2 b33) (neg2 b40)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d10627 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b49 : v 49 := u7x0 (d10620 v h) b85 (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b71 : ¬ v 71 := u6x0 (d10621 v h) (neg2 b62) b41 b34 b36 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b63 : v 63 := u11x0 (d10622 v h) b82 (neg2 b62) b57 b7 b41 (neg2 b49) (neg2 b43) b5 b70 (neg2 b48)
  have b89 : v 89 := u11x0 (d10623 v h) (neg2 b63) b47 b82 b84 b7 b35 b41 b34 b36 b5
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b54 : ¬ v 54 := u9x0 (d10626 v h) b45 (neg2 b33) (neg2 b40) b71 b35 b34 (neg2 b43) (neg2 b29)
  have b76 : ¬ v 76 := u10x1 (d10625 v h) b54 b45 (neg2 b63) b47 b35 b41 (neg2 b49) b34 (neg2 b48)
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b83 : v 83 := u5x3 h.g40.c7355 (neg2 b63) b47 b76 (neg2 b89)
  exact u4x4 (d10184 v h) (neg2 b83) (neg2 b90) b34 b41

theorem d10628 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 85 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b77 : ¬ v 77 := u4x0 h.g25.c4290 b49 (neg2 b56) (neg2 b63)
  have b84 : ¬ v 84 := u4x0 h.g26.c4479 b49 (neg2 b56) (neg2 b63)
  have b45 : v 45 := u4x0 h.g23.c4074 (neg2 b56) (neg2 b63) b49
  have b69 : ¬ v 69 := u5x0 h.g31.c5087 b36 b77 b84 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b35 : v 35 := u4x2 h.g49.c8535 (neg2 b63) b49 b83
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b61 : ¬ v 61 := u5x0 h.g40.c7309 b33 (neg2 b75) b83 b90
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  exact u4x4 h.g5.c649 (neg2 b75) b5 b61 b68

theorem d10629 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10627 v h) (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b41 : v 41 := u10x0 (d10628 v h) b49 (neg2 b85) b34 (neg2 b43) (neg2 b42) b36 (neg2 b29) b5 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4245 b47 (neg2 b63) b49
  exact u4x4 h.g47.c8328 (neg2 b56) b49 b75 b82

theorem d10630 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b85 : v 85 := u6x0 (d10627 v h) (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b49 : v 49 := u6x0 (d10629 v h) (neg2 b43) (neg2 b42) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7365 (neg2 b63) b47 b83
  have b50 : ¬ v 50 := u5x0 h.g27.c4574 b1 b75 b82 (neg2 b85)
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b91 : v 91 := u5x4 h.g34.c6271 (neg2 b64) b3 b31 b38
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  exact u5x5 h.g48.c8471 (neg2 b61) b35 (neg2 b77) b83 (neg2 b91)

theorem d10631 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g30.c4941 b43 (neg2 b71) b36
  have b64 : ¬ v 64 := u5x0 h.g30.c4968 b1 (neg2 b71) b36 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4590 b1 (neg2 b71) b36 b43
  have b41 : ¬ v 41 := u7x1 (d10604 v h) b63 (neg2 b71) (neg2 b42) b36 b5 b70
  exact u4x4 h.g19.c3526 b36 b50 b41 b64

theorem d10632 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 41 ∨ v 85 ∨ v 34 ∨ v 49 ∨ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b35 : v 35 := u10x0 (d10608 v h) b63 b41 b82 (neg2 b78) b49 b34 b36 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b62 : v 62 := u5x3 h.g25.c4305 (neg2 b78) b43 b55 b49
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b83 : ¬ v 83 := u8x1 (d10316 v h) (neg2 b76) b63 b54 b34 b41 b36 b5
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b57 : ¬ v 57 := u5x0 h.g39.c7210 b5 b33 b83 b90
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b7 : v 7 := u4x1 h.g8.c1065 (neg2 b91) b56 b63
  exact u6x6 (d10609 v h) (neg2 b32) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)

theorem d10633 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 85 ∨ v 34 ∨ v 49 ∨ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b63 : v 63 := u10x0 (d10632 v h) b41 b85 b34 b49 b43 (neg2 b42) b36 b5 b70
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b55 : v 55 := u5x2 h.g25.c4308 (neg2 b78) b43 (neg2 b63) b49
  have b35 : v 35 := u9x0 (d10613 v h) (neg2 b63) b41 b82 b49 b34 b36 b5 b70
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  exact u4x4 h.g18.c3463 (neg2 b89) b33 b34 b70

theorem d10634 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 34 ∨ v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b41 : v 41 := u9x0 (d10633 v h) b85 b34 b49 b43 (neg2 b42) b36 b5 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b7 : v 7 := u5x4 h.g6.c735 (neg2 b78) b1 b5 (neg2 b57)
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  exact u5x5 h.g43.c7696 (neg2 b50) b6 b34 b82 b89

theorem d10635 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 49 ∨ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b62 : ¬ v 62 := u5x3 h.g21.c3820 (neg2 b85) b36 b56 b70
  have b41 : v 41 := u5x3 h.g21.c3823 (neg2 b85) b36 b56 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  exact u5x5 h.g6.c732 (neg2 b78) b1 b5 b62 b7

theorem d10636 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 7 ∨ v 35 ∨ v 63 ∨ v 41 ∨ v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u7x0 (d10635 v h) b49 b43 (neg2 b42) b36 b5 b70
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b34 : v 34 := u7x1 (d10634 v h) b85 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b57 : ¬ v 57 := u5x3 h.g6.c733 (neg2 b78) b1 b5 b69
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b84 : v 84 := u4x2 h.g41.c7507 (neg2 b68) b33 b91
  have b61 : ¬ v 61 := u4x0 h.g48.c8484 b35 (neg2 b84) b49
  have b32 : v 32 := u13x2 (d10520 v h) b57 b61 b71 b43 (neg2 b6) (neg2 b78) b35 (neg2 b42) b85 b49 b5 (neg2 b48)
  have b27 : ¬ v 27 := u8x0 (d10546 v h) b54 (neg2 b75) b61 (neg2 b7) (neg2 b47) (neg2 b6) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b88 : v 88 := u4x3 h.g43.c7666 b27 (neg2 b76) b41
  exact u5x5 h.g8.c1000 (neg2 b88) b4 b5 b63 b70

theorem d10637 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 41 ∨ ¬ v 78 ∨ v 49 ∨ v 43 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : v 55 := u5x2 h.g25.c4305 (neg2 b78) b43 b62 b49
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  exact u4x4 h.g19.c3535 b36 (neg2 b55) b41 b64

theorem d10638 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 63 ∨ v 41 ∨ v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u7x0 (d10635 v h) b49 b43 (neg2 b42) b36 b5 b70
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b7 : ¬ v 7 := u10x1 (d10636 v h) (neg2 b76) b35 b63 b41 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d10639 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 41 ∨ v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u7x0 (d10635 v h) b49 b43 (neg2 b42) b36 b5 b70
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b34 : v 34 := u7x1 (d10634 v h) b85 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b35 : v 35 := u8x0 (d10638 v h) b63 b41 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b54 : v 54 := u4x2 h.g21.c3769 (neg2 b76) b41 b68
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10640 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u7x0 (d10635 v h) b49 b43 (neg2 b42) b36 b5 b70
  have b34 : v 34 := u7x1 (d10634 v h) b85 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b63 : v 63 := u7x0 (d10639 v h) b41 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b47 : v 47 := u5x2 h.g25.c4326 (neg2 b78) b43 (neg2 b63) b49
  have b50 : v 50 := u4x1 h.g23.c4011 b43 (neg2 b63) b49
  have b55 : v 55 := u5x2 h.g25.c4308 (neg2 b78) b43 (neg2 b63) b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b61 : v 61 := u4x2 h.g5.c650 (neg2 b75) b5 (neg2 b64)
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d10641 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b85 : ¬ v 85 := u7x0 (d10635 v h) b49 b43 (neg2 b42) b36 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b34 : v 34 := u7x1 (d10634 v h) b85 b49 (neg2 b42) b5 b70 (neg2 b48)
  have b41 : v 41 := u6x0 (d10640 v h) b49 (neg2 b42) b5 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b7 : v 7 := u5x4 h.g6.c735 (neg2 b78) b1 b5 (neg2 b57)
  have b83 : v 83 := u5x3 h.g39.c7212 (neg2 b57) b5 b33 b47
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  exact u4x4 h.g42.c7573 b6 b71 (neg2 b83) b85

theorem d10642 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 34 ∨ ¬ v 49 ∨ v 71 ∨ v 43 ∨ ¬ v 42 ∨ v 36 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b77 : v 77 := u5x2 h.g30.c4959 (neg2 b64) b1 b36 b43
  have b33 : v 33 := u5x2 h.g40.c7401 (neg2 b64) b5 b84 b47
  have b75 : ¬ v 75 := u5x2 h.g40.c7392 (neg2 b64) b5 b84 b47
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b83 : ¬ v 83 := u5x0 h.g17.c3282 b34 b55 (neg2 b61) b35
  have b90 : ¬ v 90 := u5x0 h.g18.c3471 b34 b56 (neg2 b61) b35
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d10643 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10641 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b85 : v 85 := u9x0 (d10642 v h) b34 (neg2 b49) b71 b43 (neg2 b42) b36 b5 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  exact u4x4 h.g17.c3284 (neg2 b83) b34 b55 (neg2 b68)

theorem d10644 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u5x0 (d10641 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b34 : v 34 := u5x0 (d10643 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d10631 v h) b43 (neg2 b42) b36 b5 b70
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b77 : v 77 := u5x2 h.g30.c4959 (neg2 b64) b1 b36 b43
  have b75 : ¬ v 75 := u5x2 h.g40.c7392 (neg2 b64) b5 b84 b47
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4578 b1 b75 (neg2 b78) b43
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b27 : v 27 := u4x1 h.g14.c2797 (neg2 b83) b55 b69
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d10645 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10630 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b49 : v 49 := u5x0 (d10641 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b34 : v 34 := u5x0 (d10643 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u5x0 (d10644 v h) (neg2 b42) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b84 : v 84 := u5x3 h.g40.c7392 (neg2 b64) b5 (neg2 b75) b47
  exact u4x4 h.g17.c3309 (neg2 b84) b35 b55 (neg2 b61)

theorem d10646 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 85 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b62 : ¬ v 62 := u6x1 (d10621 v h) (neg2 b71) b41 b34 b36 b70
  have b89 : v 89 := u5x4 h.g27.c4588 (neg2 b50) b1 (neg2 b71) b36
  have b33 : v 33 := u9x0 (d10599 v h) b62 b41 (neg2 b71) b85 b34 b36 b5 b70
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b75 : ¬ v 75 := u4x0 h.g24.c4245 b47 (neg2 b63) b49
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b91 : ¬ v 91 := u5x0 h.g22.c3985 b42 b56 b41 b70
  have b78 : v 78 := u4x2 h.g33.c5806 b3 b31 b85
  have b69 : ¬ v 69 := u5x0 h.g31.c5098 b36 (neg2 b71) (neg2 b78) b91
  exact u5x5 h.g6.c712 (neg2 b78) b1 b55 b62 b69

theorem d10647 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 7 ∨ v 71 ∨ v 85 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10648 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 56 ∨ v 89 ∨ v 82 ∨ ¬ v 6 ∨ ¬ v 50 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  have b4 : v 4 := u5x1 h.g35.c6535 (neg2 b50) b32 b82 b89
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d10649 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 82 ∨ ¬ v 78 ∨ ¬ v 7 ∨ ¬ v 6 ∨ v 41 ∨ v 34 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b35 : v 35 := u10x0 (d10608 v h) b63 b41 b82 (neg2 b78) b49 b34 b36 b5 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b32 : v 32 := u7x0 (d10648 v h) (neg2 b56) b89 b82 (neg2 b6) (neg2 b50) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  have b74 : ¬ v 74 := u5x2 h.g35.c6526 (neg2 b50) b4 b82 b89
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10650 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b40 : v 40 := u4x1 h.g19.c3546 b36 b41 b42
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b71 : ¬ v 71 := u8x0 (d10646 v h) b85 b41 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b63 : v 63 := u11x0 (d10649 v h) b82 (neg2 b78) (neg2 b7) (neg2 b6) b41 b34 b49 b5 b70 (neg2 b48)
  have b35 : v 35 := u4x2 h.g49.c8541 (neg2 b63) b49 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b77 : ¬ v 77 := u4x2 h.g49.c8532 (neg2 b63) b49 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4470 b49 b55 (neg2 b63)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b89 : v 89 := u5x4 h.g43.c7795 (neg2 b54) b34 (neg2 b76) b82
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  have b75 : ¬ v 75 := u4x0 h.g24.c4245 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b88 : ¬ v 88 := u5x0 h.g18.c3427 b32 (neg2 b54) b34 b70
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b91 : ¬ v 91 := u5x0 h.g22.c3985 b42 b56 b41 b70
  have b25 : ¬ v 25 := u4x0 h.g3.c374 (neg2 b46) (neg2 b27) (neg2 b48)
  exact u5x5 h.g37.c6976 (neg2 b67) b25 b77 b84 b91

theorem d10651 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b85 : v 85 := u7x0 (d10650 v h) b41 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b47 : v 47 := u5x1 h.g24.c4236 (neg2 b75) (neg2 b56) (neg2 b63) b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  exact u4x4 h.g18.c3463 (neg2 b89) b33 b34 b70

theorem d10652 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 71 ∨ v 34 ∨ v 49 ∨ v 42 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b90 : v 90 := u5x4 h.g29.c4777 (neg2 b57) b1 (neg2 b71) b36
  have b68 : v 68 := u5x4 h.g5.c544 (neg2 b71) b1 b5 (neg2 b57)
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d10653 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b41 : v 41 := u6x0 (d10651 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d10605 v h) (neg2 b71) b36 b5 b70
  have b89 : v 89 := u7x0 (d10652 v h) (neg2 b71) b34 b49 b42 b36 b5
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d10654 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 54 ∨ ¬ v 78 ∨ v 34 ∨ v 49 ∨ v 42 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  exact u5x5 h.g31.c5089 (neg2 b69) b36 b77 (neg2 b78) b91

theorem d10655 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 6 ∨ v 71 ∨ v 85 ∨ ¬ v 41 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10656 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 46 ∨ ¬ v 35 ∨ v 63 ∨ v 71 ∨ v 85 ∨ v 49 ∨ v 42 ∨ ¬ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b74 : ¬ v 74 := u4x2 h.g36.c6690 (neg2 b56) b46 b82
  have b32 : v 32 := u4x2 h.g36.c6699 (neg2 b56) b46 b82
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d10657 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 32 ∨ v 46 ∨ ¬ v 6 ∨ v 89 ∨ v 82 ∨ v 47 ∨ ¬ v 41 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : v 75 := u5x2 h.g27.c4579 (neg2 b50) b1 b36 b89
  have b4 : v 4 := u5x1 h.g35.c6535 (neg2 b50) b32 b82 b89
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  exact u4x4 h.g37.c6840 (neg2 b61) b32 b39 b46

theorem d10658 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 91 ∨ v 46 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 47 ∨ ¬ v 43 ∨ v 49 ∨ v 42 ∨ v 36 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  have b81 : ¬ v 81 := u5x0 h.g26.c4404 b46 b47 b62 b49
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  exact u6x6 (d9520 v h) (neg2 b35) (neg2 b43) (neg2 b22) (neg2 b77) (neg2 b29) b81

theorem d10659 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 63 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b71 : ¬ v 71 := u7x0 (d10653 v h) b85 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b35 : v 35 := u9x0 (d10654 v h) b54 (neg2 b78) b34 b49 b42 b36 b5 b70
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b41 : v 41 := u6x0 (d10651 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b56 : ¬ v 56 := u11x0 (d10656 v h) b46 (neg2 b35) b63 b71 b85 b49 b42 (neg2 b29) b5 b70
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b50 : v 50 := u12x0 (d10658 v h) b91 b46 (neg2 b35) (neg2 b78) b47 (neg2 b43) b49 b42 b36 (neg2 b29) b5
  have b75 : v 75 := u5x2 h.g27.c4579 (neg2 b50) b1 b36 b89
  have b32 : v 32 := u10x1 (d10657 v h) (neg2 b50) b46 (neg2 b6) b89 b82 b47 (neg2 b41) b49 b36
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  have b74 : ¬ v 74 := u5x2 h.g35.c6526 (neg2 b50) b4 b82 b89
  have b26 : v 26 := u4x0 h.g39.c7176 (neg2 b75) b81 b47
  have b27 : v 27 := u4x0 h.g42.c7651 b74 b81 b88
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d10660 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u7x0 (d10653 v h) b85 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b41 : v 41 := u6x0 (d10651 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b6 : ¬ v 6 := u8x0 (d10659 v h) b63 b85 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b76 : v 76 := u5x2 h.g29.c4768 (neg2 b57) b1 b36 b90
  have b75 : ¬ v 75 := u5x2 h.g39.c7201 (neg2 b57) b5 b83 b90
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  exact u4x4 h.g22.c3981 (neg2 b91) b42 b56 b63

theorem d10661 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d10651 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b47 : ¬ v 47 := u7x0 (d10606 v h) (neg2 b41) b85 (neg2 b43) (neg2 b29) b5 (neg2 b48)
  have b71 : ¬ v 71 := u7x0 (d10653 v h) b85 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b63 : v 63 := u7x0 (d10660 v h) b85 (neg2 b43) b49 b5 b70 (neg2 b48)
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b3 : v 3 := u4x0 h.g33.c5794 b71 b38 b85
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d10662 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b41 : v 41 := u6x0 (d10651 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b85 : v 85 := u6x0 (d10661 v h) (neg2 b43) b49 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  exact u4x4 h.g24.c4245 (neg2 b75) b47 (neg2 b63) b49

theorem d10663 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 85 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d10662 v h) b49 b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b71 : ¬ v 71 := u5x2 h.g27.c4590 (neg2 b50) b1 b36 b43
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b63 : ¬ v 63 := u5x3 h.g25.c4308 (neg2 b78) b43 b55 b49
  have b34 : v 34 := u11x6 (d10649 v h) b63 b82 (neg2 b78) (neg2 b7) (neg2 b6) b41 b49 b5 b70 (neg2 b48)
  have b35 : v 35 := u4x2 h.g49.c8514 (neg2 b62) b42 b49
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d10664 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 43 ∨ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4779 b1 (neg2 b71) b36 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4590 b1 (neg2 b71) b36 b43
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d10665 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10662 v h) b49 b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b41 : v 41 := u6x0 (d10663 v h) b85 b49 b5 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  exact u4x4 h.g31.c5094 (neg2 b69) b36 b77 b43

theorem d10666 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d10662 v h) b49 b5 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10665 v h) b49 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b41 : v 41 := u5x3 h.g21.c3823 (neg2 b85) b36 b56 b70
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d10667 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b49 : v 49 := u4x0 (d10666 v h) b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b71 : ¬ v 71 := u5x1 (d10605 v h) b6 b36 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b91 : v 91 := u5x4 h.g31.c5089 (neg2 b69) b36 b77 (neg2 b78)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1744 b15 b50 b20 b64

theorem d10668 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u4x0 (d10666 v h) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d10507 v h) b5 (neg2 b48) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b85 : v 85 := u5x0 (d10667 v h) (neg2 b43) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b47 : v 47 := u4x1 h.g40.c7365 (neg2 b63) (neg2 b75) b83
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d10669 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10668 v h) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b49 : v 49 := u4x0 (d10666 v h) b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b62 : ¬ v 62 := u4x0 h.g48.c8503 b42 (neg2 b77) b90
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b75 : ¬ v 75 := u5x2 h.g39.c7201 (neg2 b57) b5 b83 b90
  have b33 : v 33 := u5x2 h.g39.c7210 (neg2 b57) b5 b83 b90
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b35 : v 35 := u4x1 h.g17.c3306 (neg2 b84) b55 b62
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  exact u7x7 (d10647 v h) (neg2 b32) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)

theorem d10670 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 91 ∨ v 7 ∨ v 55 ∨ ¬ v 50 ∨ ¬ v 85 ∨ v 43 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b78 : ¬ v 78 := u5x0 h.g25.c4306 b43 b55 (neg2 b63) b69
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b84 : v 84 := u5x3 h.g40.c7390 (neg2 b64) b5 (neg2 b75) b91
  have b89 : ¬ v 89 := u6x0 (d9145 v h) b78 b5 b1 b36 (neg2 b85)
  exact u5x5 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84) b89

theorem d10671 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10592 v h) b5 b70 (neg2 b48)
  have b42 : ¬ v 42 := u4x0 (d10645 v h) b5 b70 (neg2 b48)
  have b49 : v 49 := u4x0 (d10666 v h) b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10668 v h) b5 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b85 : v 85 := u4x0 (d10669 v h) b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b41 : v 41 := u10x0 (d10670 v h) b91 b7 b55 (neg2 b50) (neg2 b85) b43 b36 b5 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b84 : v 84 := u5x3 h.g40.c7392 (neg2 b64) b5 (neg2 b75) b47
  have b34 : v 34 := u4x1 h.g45.c7996 (neg2 b68) (neg2 b83) b91
  have b35 : v 35 := u4x1 h.g17.c3309 (neg2 b84) b55 (neg2 b61)
  exact u4x4 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35) (neg2 b49)

theorem d10672 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 50 ∨ v 78 ∨ v 75 ∨ v 89 ∨ ¬ v 7 ∨ v 47 ∨ v 85 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u5x3 h.g35.c6520 (neg2 b50) b4 b75 b89
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10673 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 33 ∨ ¬ v 68 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u7x7 (d10519 v h) (neg2 b4) (neg2 b68) (neg2 b7) b32 (neg2 b6) (neg2 b42) (neg2 b48)

theorem d10674 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 4 ∨ ¬ v 33 ∨ v 75 ∨ v 64 ∨ v 57 ∨ v 35 ∨ v 89 ∨ v 40 ∨ ¬ v 7 ∨ v 47 ∨ v 34 ∨ v 85 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b50 : ¬ v 50 := u10x1 (d10672 v h) b4 b78 b75 b89 (neg2 b7) b47 b85 b49 (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d10675 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 89 ∨ v 90 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b57 : ¬ v 57 := u5x0 h.g29.c4771 b1 (neg2 b71) b83 b90
  have b68 : v 68 := u5x4 h.g4.c523 (neg2 b71) b1 b54 b61
  have b64 : ¬ v 64 := u5x4 h.g4.c524 (neg2 b71) b1 b54 b61
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8328 (neg2 b56) b49 b75
  have b4 : ¬ v 4 := u8x0 (d10673 v h) (neg2 b33) (neg2 b68) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  have b78 : v 78 := u15x0 (d10674 v h) b4 (neg2 b33) b75 b64 b57 b35 b89 b40 (neg2 b7) b47 b34 b85 b49 (neg2 b5)
  have b50 : ¬ v 50 := u5x0 h.g27.c4585 b1 (neg2 b71) (neg2 b78) b89
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  exact u5x5 h.g14.c2770 (neg2 b82) b26 b55 b27 b69

theorem d10676 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b35 : v 35 := u13x0 (d10675 v h) b89 b90 (neg2 b7) b34 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  exact u5x5 h.g4.c524 (neg2 b71) b1 b54 b61 (neg2 b64)

theorem d10677 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 35 ∨ v 7 ∨ v 34 ∨ ¬ v 71 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  exact u4x4 h.g48.c8481 (neg2 b61) b35 b83 b49

theorem d10678 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 7 ∨ ¬ v 6 ∨ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : v 89 := u7x0 (d10677 v h) b35 b7 b34 (neg2 b71) b41 b49
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b40 : v 40 := u4x1 h.g22.c3943 (neg2 b89) b63 b70
  have b29 : ¬ v 29 := u6x4 (d10512 v h) (neg2 b89) b41 b34 (neg2 b36) b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  exact u5x5 h.g12.c2475 (neg2 b71) b22 b54 b27 b28

theorem d10679 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 84 ∨ v 82 ∨ ¬ v 64 ∨ ¬ v 69 ∨ v 77 ∨ v 78 ∨ v 89 ∨ v 29 ∨ ¬ v 35 ∨ v 34 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b88 : ¬ v 88 := u5x4 h.g37.c6896 (neg2 b64) b4 b77 b84
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b53 : v 53 := u4x1 h.g20.c3608 b39 b41 (neg2 b69)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  exact u5x5 h.g28.c4672 (neg2 b53) b22 b29 b82 b89

theorem d10680 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 69 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  exact u4x4 h.g38.c7038 (neg2 b69) b39 b77 b46

theorem d10681 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 29 ∨ ¬ v 35 ∨ v 7 ∨ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4882 (neg2 b61) b29 (neg2 b71) b90
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b76 : ¬ v 76 := u5x1 (d10180 v h) b89 (neg2 b83) b34 b41
  have b69 : v 69 := u5x4 h.g17.c3280 (neg2 b83) b34 b55 (neg2 b61)
  have b91 : v 91 := u5x4 h.g45.c8005 (neg2 b69) b41 b77 (neg2 b83)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b50 : ¬ v 50 := u5x2 h.g8.c1072 (neg2 b91) b7 b63 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b84 : v 84 := u16x1 (d10679 v h) b4 b82 (neg2 b64) (neg2 b69) b77 b78 b89 b29 (neg2 b35) b34 b41 b85 (neg2 b42) (neg2 b43) (neg2 b48)
  have b62 : ¬ v 62 := u5x4 (d10150 v h) b76 (neg2 b35) (neg2 b32) b90
  exact u4x4 h.g26.c4485 (neg2 b84) b49 b47 b62

theorem d10682 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 35 ∨ ¬ v 48 ∨ v 7 ∨ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : v 89 := u14x0 (d10681 v h) b29 (neg2 b35) b7 b34 b63 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  have b40 : v 40 := u4x1 h.g22.c3943 (neg2 b89) b63 b70
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10683 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u10x0 (d10676 v h) b34 (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b35 : v 35 := u12x0 (d10678 v h) b7 (neg2 b6) b34 b63 (neg2 b71) b41 (neg2 b36) (neg2 b42) b49 (neg2 b5) b70
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  exact u13x13 (d10682 v h) b29 (neg2 b35) (neg2 b48) b7 b34 b63 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 b70

theorem d10684 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 35 ∨ v 40 ∨ v 29 ∨ ¬ v 34 ∨ ¬ v 71 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : v 54 := u5x2 h.g4.c526 (neg2 b71) b1 (neg2 b57) b68
  exact u4x4 h.g47.c8292 (neg2 b54) b35 b82 b49

theorem d10685 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 35 ∨ v 89 ∨ v 29 ∨ v 63 ∨ ¬ v 71 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b50 : ¬ v 50 := u5x0 h.g27.c4591 b1 b29 b82 b89
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b68 : v 68 := u5x4 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57)
  exact u4x4 h.g31.c5077 (neg2 b68) b29 b84 b91

theorem d10686 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 40 ∨ v 29 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10684 v h) b35 b40 b29 (neg2 b34) (neg2 b71) b49 (neg2 b5) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b47 : v 47 := u9x0 (d10685 v h) b62 b35 b89 b29 b63 (neg2 b71) b49 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  exact u5x5 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57) b68

theorem d10687 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 6 ∨ v 33 ∨ v 89 ∨ v 40 ∨ v 29 ∨ ¬ v 71 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  exact u5x5 h.g4.c529 (neg2 b71) b1 b54 b6 b68

theorem d10688 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 35 ∨ v 40 ∨ ¬ v 7 ∨ v 29 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b68 : v 68 := u5x4 h.g4.c523 (neg2 b71) b1 b54 b61
  have b78 : ¬ v 78 := u6x2 (d10437 v h) b40 (neg2 b68) b41 b29 b70
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b88 : ¬ v 88 := u5x0 h.g22.c3922 b39 b40 b41 b70
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b22 : v 22 := u5x1 h.g12.c2468 (neg2 b71) b54 b61 (neg2 b67)
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d10689 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b35 : v 35 := u11x0 (d10686 v h) b40 b29 (neg2 b34) b63 (neg2 b71) b41 b85 b49 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b47 : v 47 := u9x0 (d10687 v h) b62 b6 b33 b89 b40 b29 (neg2 b71) b49
  have b54 : v 54 := u13x0 (d10688 v h) (neg2 b47) b33 (neg2 b35) b40 (neg2 b7) b29 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b70
  have b78 : ¬ v 78 := u5x3 h.g28.c4693 (neg2 b54) b29 (neg2 b71) b89
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  exact u4x4 h.g20.c3626 b39 b40 b41 (neg2 b69)

theorem d10690 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 78 ∨ v 35 ∨ v 7 ∨ v 29 ∨ v 63 ∨ ¬ v 71 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  exact u4x4 h.g28.c4702 (neg2 b54) b29 (neg2 b78) b89

theorem d10691 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 7 ∨ v 29 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 85 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b33 : v 33 := u8x0 (d10690 v h) (neg2 b78) b35 b7 b29 b63 (neg2 b71) b70
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  exact u5x5 h.g29.c4765 (neg2 b57) b1 b76 (neg2 b78) b90

theorem d10692 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 89 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 29 ∨ ¬ v 71 ∨ v 41 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b54 : v 54 := u5x2 h.g4.c525 (neg2 b71) b1 b61 b7
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  exact u4x4 h.g28.c4699 (neg2 b54) b29 b82 b89

theorem d10693 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 40 ∨ ¬ v 59 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 29 ∨ ¬ v 71 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b15 : v 15 := u5x1 h.g10.c1822 (neg2 b71) b54 (neg2 b59) b68
  have b20 : ¬ v 20 := u4x2 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b48)
  have b21 : ¬ v 21 := u4x2 h.g2.c279 (neg2 b15) (neg2 b36) (neg2 b42)
  have b19 : ¬ v 19 := u4x2 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b40)
  exact u4x4 h.g11.c2169 (neg2 b83) b20 b19 b21

theorem d10694 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u10x0 (d10683 v h) b63 (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u11x0 (d10689 v h) (neg2 b34) b63 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b59 : v 59 := u4x2 h.g23.c4080 b45 b47 b49
  have b40 : v 40 := u10x0 (d10692 v h) b89 b33 b47 b7 b29 (neg2 b71) b41 b49 b70
  have b54 : v 54 := u12x0 (d10693 v h) (neg2 b40) (neg2 b59) b33 b47 b7 b29 (neg2 b71) (neg2 b36) (neg2 b42) (neg2 b43) (neg2 b48)
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7323 b33 (neg2 b82) b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b50 : ¬ v 50 := u5x2 h.g4.c534 (neg2 b71) b1 b61 b7
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d10695 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 89 ∨ v 76 ∨ v 6 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b78 : ¬ v 78 := u5x3 h.g28.c4693 (neg2 b54) b29 (neg2 b71) b89
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b47 : v 47 := u4x1 h.g26.c4431 (neg2 b82) b62 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b55 : ¬ v 55 := u10x4 (d9927 v h) b33 (neg2 b42) (neg2 b82) b78 b40 b29 b62 b6 b70
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b83 : ¬ v 83 := u5x0 h.g6.c849 b6 b55 b62 b7
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b57 : ¬ v 57 := u5x0 h.g29.c4771 b1 (neg2 b71) b83 b90
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b4 : v 4 := u5x1 h.g37.c6915 (neg2 b64) b32 b84 b46
  have b60 : v 60 := u4x2 h.g23.c4098 b46 (neg2 b56) b49
  have b25 : v 25 := u5x1 h.g36.c6807 (neg2 b60) b32 b83 b46
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  exact u4x4 h.g0.c58 (neg2 b4) (neg2 b25) (neg2 b5) (neg2 b26)

theorem d10696 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 76 ∨ v 6 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b40 : v 40 := u15x0 (d10695 v h) b89 b76 b6 (neg2 b35) b7 (neg2 b34) b63 (neg2 b71) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b12 : v 12 := u4x0 h.g38.c7134 b33 (neg2 b82) b47
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b14 : ¬ v 14 := u4x2 h.g1.c209 (neg2 b12) (neg2 b40) (neg2 b42)
  have b27 : v 27 := u4x2 h.g12.c2394 b22 b50 b28
  have b13 : v 13 := u4x2 h.g8.c1098 b8 b50 b14
  exact u4x4 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b13) (neg2 b27)

theorem d10697 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 6 ∨ ¬ v 48 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : v 89 := u14x0 (d10696 v h) b76 b6 (neg2 b35) b7 (neg2 b34) b63 (neg2 b71) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  have b40 : v 40 := u4x1 h.g22.c3943 (neg2 b89) b63 b70
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10698 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b34 : v 34 := u10x0 (d10683 v h) b63 (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u11x0 (d10689 v h) (neg2 b34) b63 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b35 : v 35 := u11x0 (d10691 v h) b7 b29 (neg2 b34) b63 (neg2 b71) b41 b85 b49 (neg2 b5) b70
  have b6 : ¬ v 6 := u10x0 (d10694 v h) b63 (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  exact u13x13 (d10697 v h) b76 b6 (neg2 b48) (neg2 b35) b7 (neg2 b34) b63 (neg2 b71) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70

theorem d10699 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 63 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b31 : v 31 := u4x1 h.g33.c5812 b3 b38 b85
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d10700 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 78 ∨ v 40 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b38 : v 38 := u4x0 h.g20.c3599 b40 b41 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32) (neg2 b39)

theorem d10701 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 56 ∨ ¬ v 57 ∨ v 35 ∨ v 33 ∨ v 90 ∨ v 40 ∨ ¬ v 7 ∨ v 76 ∨ v 6 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d10702 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 90 ∨ ¬ v 7 ∨ v 76 ∨ ¬ v 63 ∨ ¬ v 42 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u5x5 h.g37.c6874 (neg2 b63) b46 b76 b39 b90

theorem d10703 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 4 ∨ v 33 ∨ v 90 ∨ v 40 ∨ ¬ v 7 ∨ v 29 ∨ v 76 ∨ v 6 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b56 : v 56 := u12x1 (d10701 v h) b4 (neg2 b57) b35 b33 b90 b40 (neg2 b7) b76 b6 (neg2 b5) b70
  exact u4x4 h.g47.c8346 (neg2 b56) b49 b35 b82

theorem d10704 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b63 : v 63 := u9x0 (d10698 v h) (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10699 v h) (neg2 b63) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b4 : ¬ v 4 := u7x0 (d10702 v h) b90 (neg2 b7) b76 (neg2 b63) (neg2 b42) (neg2 b5)
  have b35 : v 35 := u12x0 (d10703 v h) b4 b33 b90 b40 (neg2 b7) b29 b76 b6 b49 (neg2 b5) b70
  have b54 : v 54 := u13x0 (d10688 v h) (neg2 b47) b33 (neg2 b35) b40 (neg2 b7) b29 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b70
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b78 : ¬ v 78 := u5x3 h.g28.c4693 (neg2 b54) b29 (neg2 b71) b89
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  exact u9x9 (d10700 v h) (neg2 b69) b78 b40 (neg2 b7) b41 (neg2 b36) b85 (neg2 b42) (neg2 b43)

theorem d10705 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 90 ∨ ¬ v 54 ∨ v 7 ∨ v 29 ∨ ¬ v 71 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  exact u5x5 h.g29.c4774 (neg2 b57) b1 (neg2 b71) (neg2 b78) b90

theorem d10706 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 55 ∨ ¬ v 54 ∨ v 29 ∨ v 76 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 63 ∨ ¬ v 71 ∨ v 41 ∨ ¬ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b78 : ¬ v 78 := u5x3 h.g28.c4693 (neg2 b54) b29 (neg2 b71) b89
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  exact u10x10 (d9927 v h) b33 (neg2 b42) (neg2 b82) b78 (neg2 b55) b40 b29 b62 b6 b70

theorem d10707 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b63 : v 63 := u9x0 (d10698 v h) (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10699 v h) (neg2 b63) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b7 : ¬ v 7 := u9x0 (d10704 v h) (neg2 b71) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b40 : v 40 := u13x0 (d10706 v h) (neg2 b55) (neg2 b54) b29 b76 (neg2 b34) b6 (neg2 b63) (neg2 b71) b41 (neg2 b42) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b3 : v 3 := u4x0 h.g33.c5812 b31 b38 b85
  have b4 : v 4 := u4x0 h.g35.c6460 b32 b39 b85
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d10708 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ v 89 ∨ ¬ v 7 ∨ v 34 ∨ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : v 33 := u4x1 h.g15.c3060 b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b78 : ¬ v 78 := u5x0 h.g16.c3150 b29 b55 b34 b35
  have b82 : v 82 := u5x3 h.g27.c4591 (neg2 b50) b1 b29 b89
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b68 : ¬ v 68 := u8x2 (d10673 v h) (neg2 b4) (neg2 b33) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  have b76 : v 76 := u5x2 h.g40.c7332 (neg2 b62) b40 (neg2 b82) b47
  exact u5x5 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62) b68

theorem d10709 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 7 ∨ v 34 ∨ v 63 ∨ v 71 ∨ v 41 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b88 : v 88 := u7x0 (d9568 v h) b41 b40 b34 b33 (neg2 b6) (neg2 b5)
  exact u5x5 h.g18.c3430 (neg2 b88) b32 b33 b63 b70

theorem d10710 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 33 ∨ v 77 ∨ ¬ v 29 ∨ v 84 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b4 : ¬ v 4 := u8x0 (d10673 v h) (neg2 b33) (neg2 b68) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  exact u5x5 h.g37.c7005 (neg2 b68) b32 b77 b84 b46

theorem d10711 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 69 ∨ v 61 ∨ v 55 ∨ ¬ v 7 ∨ ¬ v 6 ∨ v 71 ∨ v 85 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b81 : ¬ v 81 := u5x0 h.g26.c4404 b46 b47 b62 b49
  have b74 : ¬ v 74 := u5x0 h.g24.c4215 b46 b47 b61 b49
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10712 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10707 v h) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b35 : ¬ v 35 := u10x0 (d10709 v h) (neg2 b7) b34 b63 b71 b41 b85 (neg2 b42) (neg2 b5) b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b29 : v 29 := u12x1 (d10708 v h) b35 b89 (neg2 b7) b34 b71 b41 b85 (neg2 b42) b49 (neg2 b5) (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b69 : ¬ v 69 := u5x0 h.g41.c7518 b40 b77 b84 b47
  have b62 : v 62 := u11x0 (d10711 v h) b69 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  exact u13x13 (d10710 v h) (neg2 b68) (neg2 b33) b77 (neg2 b29) b84 (neg2 b7) b71 (neg2 b36) b85 (neg2 b42) (neg2 b43) (neg2 b5) (neg2 b48)

theorem d10713 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 29 ∨ ¬ v 78 ∨ v 7 ∨ v 34 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b68 : ¬ v 68 := u6x1 (d10437 v h) b40 (neg2 b78) b41 b29 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  exact u4x4 h.g40.c7333 (neg2 b62) b40 b76 b90

theorem d10714 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ ¬ v 78 ∨ v 84 ∨ v 7 ∨ v 34 ∨ v 63 ∨ ¬ v 6 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : v 40 := u7x0 (d10713 v h) b29 (neg2 b78) b7 b34 b41 b70
  have b55 : v 55 := u5x2 h.g16.c3150 (neg2 b78) b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b91 : ¬ v 91 := u5x0 h.g8.c1072 b7 (neg2 b50) b63 b70
  have b62 : v 62 := u5x3 h.g6.c723 (neg2 b78) b1 (neg2 b50) b7
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b19 : v 19 := u4x1 h.g12.c2323 (neg2 b89) b63 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b76 : ¬ v 76 := u5x0 h.g21.c3775 b41 (neg2 b55) (neg2 b62) b68
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b67 : ¬ v 67 := u5x0 h.g45.c7966 b27 b34 b84 b91
  have b53 : ¬ v 53 := u4x1 h.g12.c2403 b22 b27 b28
  have b18 : v 18 := u4x0 h.g10.c1798 b53 b20 b67
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b19) (neg2 b40)

theorem d10715 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ v 84 ∨ v 7 ∨ v 34 ∨ v 63 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b40 : v 40 := u7x0 (d10713 v h) b29 (neg2 b78) b7 b34 b41 b70
  have b35 : v 35 := u13x0 (d10714 v h) b29 (neg2 b78) b84 b7 b34 b63 (neg2 b6) b41 (neg2 b36) (neg2 b42) (neg2 b5) b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b68 : ¬ v 68 := u8x0 (d10406 v h) (neg2 b78) b34 (neg2 b35) (neg2 b42) b41 b29 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b69 : v 69 := u5x4 h.g16.c3166 (neg2 b78) b29 b33 b34
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b54 : ¬ v 54 := u5x0 h.g43.c7792 b34 b75 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b62 : v 62 := u5x3 h.g6.c713 (neg2 b78) b1 b55 (neg2 b64)
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b46 : v 46 := u5x4 h.g37.c6897 (neg2 b64) b4 b77 b84
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d10716 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 68 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 7 ∨ v 34 ∨ v 71 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  exact u8x8 (d9737 v h) (neg2 b68) (neg2 b76) b71 b7 b41 b34 b32 b46

theorem d10717 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 75 ∨ ¬ v 62 ∨ v 83 ∨ v 89 ∨ ¬ v 29 ∨ v 7 ∨ v 34 ∨ v 63 ∨ v 47 ∨ v 71 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b76 : v 76 := u5x2 h.g40.c7329 (neg2 b62) b40 b83 b47
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b39 : ¬ v 39 := u10x0 (d10716 v h) (neg2 b68) (neg2 b76) (neg2 b29) b7 b34 b71 b41 (neg2 b36) (neg2 b43)
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b46 : v 46 := u5x1 h.g36.c6685 (neg2 b56) b75 b39 b89
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d10718 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10707 v h) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b7 : ¬ v 7 := u9x0 (d10712 v h) b34 (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b29 : v 29 := u13x0 (d10715 v h) (neg2 b78) b84 b7 b34 b63 (neg2 b6) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b40 : v 40 := u15x0 (d10717 v h) b75 (neg2 b62) b83 b89 (neg2 b29) b7 b34 b63 b47 b71 (neg2 b36) b85 (neg2 b43) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b31 : v 31 := u4x0 h.g16.c3114 b33 b34 b35
  have b76 : ¬ v 76 := u7x6 (d9497 v h) b33 b41 b83 b84 b34 b35
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  exact u4x4 h.g34.c6199 (neg2 b62) b38 b76 b90

theorem d10719 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 45 ∨ ¬ v 34 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b19 : v 19 := u4x0 h.g39.c7164 b33 b40 b47
  have b80 : ¬ v 80 := u5x0 h.g25.c4375 b45 b47 b62 b69
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g46.c8130 b21 b35 b80 b49

theorem d10720 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 78 ∨ v 33 ∨ v 29 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  exact u5x5 h.g16.c3160 (neg2 b78) b29 b33 b62 b69

theorem d10721 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 7 ∨ v 29 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : v 90 := u5x4 h.g29.c4783 (neg2 b57) b1 b29 (neg2 b78)
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  exact u4x4 h.g22.c3967 (neg2 b90) b41 (neg2 b55) b70

theorem d10722 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 64 ∨ ¬ v 35 ∨ ¬ v 40 ∨ v 84 ∨ v 45 ∨ ¬ v 42 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x0 h.g3.c393 (neg2 b38) (neg2 b35) (neg2 b42)
  exact u5x5 h.g34.c6267 (neg2 b64) b3 b31 b84 b45

theorem d10723 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10707 v h) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b34 : v 34 := u8x0 (d10718 v h) (neg2 b36) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b7 : ¬ v 7 := u8x0 (d10719 v h) b45 (neg2 b34) b47 (neg2 b6) (neg2 b42) b49 (neg2 b5)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b40 : v 40 := u5x0 (d10720 v h) (neg2 b78) b33 b29 b47
  have b57 : ¬ v 57 := u6x0 (d10721 v h) (neg2 b78) b7 b29 b41 b70
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b91 : v 91 := u5x4 h.g30.c4969 (neg2 b64) b1 b29 b84
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b38 : ¬ v 38 := u8x0 (d10722 v h) (neg2 b64) (neg2 b35) (neg2 b40) b84 b45 (neg2 b42) (neg2 b5)
  have b31 : v 31 := u4x2 h.g33.c6057 (neg2 b56) b45 b38
  have b3 : v 3 := u4x0 h.g33.c5796 b71 b38 b45
  exact u4x4 h.g0.c77 (neg2 b3) (neg2 b31) (neg2 b6) (neg2 b34)

theorem d10724 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 71 ∨ ¬ v 7 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b35 : v 35 := u13x0 (d10675 v h) b89 b90 (neg2 b7) b34 (neg2 b71) b41 b85 (neg2 b42) (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b33 : v 33 := u4x1 h.g41.c7515 (neg2 b68) b40 b47
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d10725 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 6 ∨ ¬ v 71 ∨ v 40 ∨ v 36 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b69 : ¬ v 69 := u5x4 h.g20.c3647 (neg2 b71) b36 b40 b61
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  exact u5x5 h.g6.c718 (neg2 b78) b1 b55 b6 b69

theorem d10726 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 7 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u10x0 (d10724 v h) (neg2 b71) (neg2 b7) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b35 : v 35 := u9x0 (d10725 v h) (neg2 b78) b83 b6 (neg2 b71) b40 b36 b49 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b69 : v 69 := u5x4 h.g6.c712 (neg2 b78) b1 b55 b62
  exact u5x5 h.g20.c3647 (neg2 b71) b36 b40 b61 (neg2 b69)

theorem d10727 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 54 ∨ v 55 ∨ v 90 ∨ ¬ v 6 ∨ v 71 ∨ ¬ v 7 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b62 : v 62 := u11x0 (d10711 v h) b69 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b4 : ¬ v 4 := u8x0 (d10673 v h) (neg2 b33) (neg2 b68) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b74 : ¬ v 74 := u5x0 h.g5.c605 b4 b54 b61 (neg2 b64)
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10728 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 71 ∨ ¬ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b61 : v 61 := u13x0 (d10727 v h) b54 b55 b90 (neg2 b6) b71 (neg2 b7) b36 b85 (neg2 b42) b49 (neg2 b5) (neg2 b48)
  have b35 : v 35 := u4x1 h.g48.c8481 (neg2 b61) b83 b49
  have b33 : v 33 := u4x1 h.g40.c7324 (neg2 b61) b40 b90
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d10729 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 89 ∨ v 61 ∨ ¬ v 78 ∨ v 6 ∨ v 40 ∨ v 36 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  exact u5x5 h.g6.c718 (neg2 b78) b1 b55 b6 b69

theorem d10730 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 89 ∨ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  exact u4x4 h.g15.c3042 b29 b50 b34 b35

theorem d10731 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 6 ∨ v 40 ∨ v 34 ∨ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b47 : v 47 := u8x0 (d10729 v h) b89 b61 (neg2 b78) b6 b40 b36 b49
  have b29 : v 29 := u5x0 (d10730 v h) b89 b35 b34 b36
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b91 : ¬ v 91 := u5x0 h.g19.c3517 b35 b33 b34 b70
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u5x0 h.g44.c7885 b6 b34 b84 b91
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  have b76 : ¬ v 76 := u4x0 h.g5.c664 b6 b54 b68
  exact u5x5 h.g29.c4768 (neg2 b57) b1 b76 b36 b90

theorem d10732 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b71 : ¬ v 71 := u9x0 (d10726 v h) (neg2 b7) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u10x0 (d10728 v h) b71 (neg2 b7) b34 b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b35 : v 35 := u10x0 (d10731 v h) (neg2 b78) b83 b6 b40 b34 b36 (neg2 b43) b49 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b88 : ¬ v 88 := u5x0 h.g18.c3436 b32 b33 b34 b70
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b47 : v 47 := u8x0 (d10729 v h) b89 b61 (neg2 b78) b6 b40 b36 b49
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g27.c4579 b1 b75 b36 b89
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d10733 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 84 ∨ v 40 ∨ ¬ v 71 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3649 (neg2 b71) b36 b40 (neg2 b62)
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d10736 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 69 ∨ v 89 ∨ v 40 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b62 : ¬ v 62 := u5x3 h.g20.c3649 (neg2 b71) b36 b40 b68
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b12 : v 12 := u4x0 h.g38.c7128 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b79 : v 79 := u4x2 h.g42.c7616 b13 b34 (neg2 b90)
  have b8 : v 8 := u5x1 h.g9.c1177 (neg2 b71) b54 b13 b68
  have b22 : v 22 := u5x1 h.g12.c2473 (neg2 b71) b54 b27 b68
  exact u6x6 (d9516 v h) (neg2 b79) (neg2 b8) b69 b55 b62 (neg2 b22)

theorem d10737 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 33 ∨ ¬ v 29 ∨ v 83 ∨ v 77 ∨ v 89 ∨ ¬ v 71 ∨ v 47 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4777 b1 (neg2 b71) b36 b90
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b64 : v 64 := u4x3 h.g19.c3520 b36 b50 b57
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u5x5 h.g37.c6897 (neg2 b64) b4 b77 b84 b46

theorem d10738 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 56 ∨ v 40 ∨ ¬ v 71 ∨ v 47 ∨ v 34 ∨ v 36 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b84 : v 84 := u6x1 (d10733 v h) (neg2 b62) b40 (neg2 b71) b34 b36
  exact u4x4 h.g47.c8331 (neg2 b56) b49 b75 (neg2 b84)

theorem d10739 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 77 ∨ v 89 ∨ v 40 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b29 : v 29 := u13x0 (d10736 v h) b69 b89 b40 (neg2 b71) b47 (neg2 b6) b7 b34 b36 b49 (neg2 b5) b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b90 : v 90 := u14x0 (d10737 v h) (neg2 b33) (neg2 b29) b83 b77 b89 (neg2 b71) b47 b7 b34 b36 (neg2 b43) b49 (neg2 b5)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b62 : ¬ v 62 := u8x0 (d10738 v h) (neg2 b56) b40 (neg2 b71) b47 b34 b36 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  have b12 : v 12 := u4x0 h.g38.c7128 (neg2 b75) b40 b47
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b8 : ¬ v 8 := u4x0 h.g1.c172 (neg2 b29) (neg2 b12) (neg2 b33)
  exact u5x5 h.g9.c1177 (neg2 b71) b8 b54 b13 b68

theorem d10740 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 40 ∨ ¬ v 71 ∨ v 47 ∨ v 34 ∨ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d10741 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 40 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u7x0 (d10740 v h) b40 (neg2 b71) b47 b34 b36 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b77 : v 77 := u14x1 (d10739 v h) (neg2 b33) b89 b40 (neg2 b71) b47 (neg2 b6) b7 b34 b36 (neg2 b43) b49 (neg2 b5) b70
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d10742 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 71 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b89 : v 89 := u13x0 (d10741 v h) b40 (neg2 b71) b47 (neg2 b6) b7 b34 b36 b85 (neg2 b43) b49 (neg2 b5) b70
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b31 : v 31 := u4x1 h.g33.c5812 b3 b38 b85
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d10743 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 71 ∨ v 47 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b35 : v 35 := u7x1 (d10677 v h) b89 b7 b34 (neg2 b71) b41 b49
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  exact u4x4 h.g40.c7320 (neg2 b61) b33 b83 b47

theorem d10744 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 6 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10732 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b40 : v 40 := u11x0 (d10742 v h) (neg2 b71) (neg2 b6) b7 b34 b36 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b62 : ¬ v 62 := u6x1 (d10621 v h) (neg2 b71) b41 b34 b36 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b89 : v 89 := u10x0 (d10743 v h) b41 (neg2 b40) (neg2 b71) b47 b7 b34 b36 (neg2 b42) b49
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  exact u5x5 h.g30.c4966 (neg2 b64) b1 (neg2 b71) b36 b91

theorem d10745 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 54 ∨ v 77 ∨ v 61 ∨ ¬ v 76 ∨ ¬ v 64 ∨ v 84 ∨ v 71 ∨ v 47 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b74 : ¬ v 74 := u5x0 h.g5.c605 b4 b54 b61 (neg2 b64)
  have b88 : ¬ v 88 := u5x4 h.g37.c6896 (neg2 b64) b4 b77 b84
  have b26 : v 26 := u4x0 h.g39.c7167 b74 b81 b47
  have b27 : v 27 := u4x0 h.g43.c7660 (neg2 b76) b81 b88
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d10746 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 35 ∨ ¬ v 33 ∨ v 89 ∨ v 40 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b91 : v 91 := u5x4 h.g30.c4957 (neg2 b64) b1 b77 b36
  have b54 : ¬ v 54 := u5x2 h.g19.c3508 (neg2 b91) b35 b34 b70
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b4 : v 4 := u12x0 (d10745 v h) b54 b77 b61 (neg2 b76) (neg2 b64) b84 b71 b47 (neg2 b6) b85 (neg2 b5)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  have b60 : v 60 := u4x2 h.g23.c4098 b46 (neg2 b56) b49
  have b25 : v 25 := u5x1 h.g36.c6807 (neg2 b60) b32 b83 b46
  have b68 : ¬ v 68 := u4x0 h.g37.c7023 b32 b84 b46
  have b27 : v 27 := u5x1 h.g13.c2605 (neg2 b76) b54 (neg2 b60) b68
  exact u4x4 h.g0.c59 (neg2 b4) (neg2 b25) (neg2 b6) (neg2 b27)

theorem d10747 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 33 ∨ v 89 ∨ v 40 ∨ v 71 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u5x0 (d10730 v h) b89 b35 b34 b36
  have b62 : ¬ v 62 := u14x0 (d10746 v h) b35 (neg2 b33) b89 b40 b84 b71 (neg2 b6) b34 b36 b85 b49 b70 (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b76 : ¬ v 76 := u5x2 (d9154 v h) b68 (neg2 b26) (neg2 b5) b54
  exact u5x5 h.g29.c4849 (neg2 b60) b22 b76 b36 b90

theorem d10748 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 68 ∨ v 54 ∨ ¬ v 76 ∨ ¬ v 64 ∨ ¬ v 33 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 85 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b4 : v 4 := u12x0 (d10745 v h) b54 b77 b61 (neg2 b76) (neg2 b64) b84 b71 b47 (neg2 b6) b85 (neg2 b5)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u5x5 h.g37.c7005 (neg2 b68) b32 b77 b84 b46

theorem d10749 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 71 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10750 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 83 ∨ ¬ v 76 ∨ ¬ v 64 ∨ v 32 ∨ ¬ v 33 ∨ v 89 ∨ v 40 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 34 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b61 : ¬ v 61 := u4x0 h.g36.c6832 b32 b83 b90
  exact u13x13 (d10748 v h) b61 (neg2 b68) b54 (neg2 b76) (neg2 b64) (neg2 b33) b84 b71 (neg2 b6) b85 b49 (neg2 b5) (neg2 b48)

theorem d10751 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 32 ∨ ¬ v 33 ∨ v 89 ∨ v 40 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b41 : v 41 := u16x0 (d10750 v h) b83 (neg2 b76) (neg2 b64) b32 (neg2 b33) b89 b40 b84 b71 (neg2 b6) b34 b85 b49 b70 (neg2 b48)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b39 : v 39 := u5x1 h.g37.c6861 (neg2 b62) b32 b83 b46
  have b4 : v 4 := u5x1 h.g37.c6915 (neg2 b64) b32 b84 b46
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d10752 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 89 ∨ v 40 ∨ v 71 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u13x0 (d10747 v h) (neg2 b33) b89 b40 b71 (neg2 b6) b7 b34 b36 b85 b49 b70 (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b62 : ¬ v 62 := u14x0 (d10751 v h) b32 (neg2 b33) b89 b40 b84 b71 (neg2 b6) b34 b36 b85 b49 b70 (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c723 (neg2 b78) b1 b62 b7
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b29 : v 29 := u5x2 h.g28.c4726 (neg2 b55) b36 b82 b89
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u4x4 h.g12.c2391 b22 b50 (neg2 b60) b28

theorem d10753 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 40 ∨ v 71 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u13x0 (d10752 v h) b89 b40 b71 (neg2 b6) b7 b34 b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  exact u4x4 h.g28.c4714 (neg2 b55) b36 b75 b89

theorem d10754 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 71 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b89 : v 89 := u12x0 (d10753 v h) b40 b71 (neg2 b6) b7 b34 b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  exact u6x6 (d10655 v h) (neg2 b46) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)

theorem d10755 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 64 ∨ v 61 ∨ ¬ v 33 ∨ v 54 ∨ v 41 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 85 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  exact u13x13 (d10748 v h) b61 (neg2 b68) b54 (neg2 b76) (neg2 b64) (neg2 b33) b84 b71 (neg2 b6) b85 b49 (neg2 b5) (neg2 b48)

theorem d10756 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 57 ∨ ¬ v 62 ∨ v 89 ∨ ¬ v 40 ∨ v 84 ∨ v 71 ∨ ¬ v 6 ∨ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b50 : ¬ v 50 := u5x0 h.g27.c4579 b1 b75 b36 b89
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b76 : ¬ v 76 := u13x0 (d10755 v h) (neg2 b64) b61 (neg2 b33) b54 b41 b84 b71 (neg2 b6) b85 b49 (neg2 b5) (neg2 b48)
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b28 : v 28 := u4x3 h.g12.c2388 b22 b50 b57
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d10757 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 6 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10732 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u9x0 (d10744 v h) (neg2 b6) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b40 : v 40 := u11x0 (d10754 v h) b71 (neg2 b6) b7 b34 b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b57 : ¬ v 57 := u5x3 h.g6.c717 (neg2 b78) b1 b55 b7
  have b33 : ¬ v 33 := u16x0 (d10756 v h) b57 (neg2 b62) b89 (neg2 b40) b84 b71 (neg2 b6) b34 b36 b85 (neg2 b42) (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d10758 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u5x5 h.g13.c2664 (neg2 b78) b22 b55 b27 b28

theorem d10759 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 55 ∨ ¬ v 89 ∨ ¬ v 40 ∨ v 47 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b29 : v 29 := u4x2 h.g30.c4921 (neg2 b62) b36 b90
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b68 : v 68 := u5x4 h.g21.c3775 (neg2 b76) b41 (neg2 b55) (neg2 b62)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u5x3 h.g47.c8345 (neg2 b56) b49 b35 (neg2 b91)
  have b63 : ¬ v 63 := u4x2 h.g26.c4434 (neg2 b82) b47 b49
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c1072 (neg2 b91) b7 b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d10760 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u8x0 (d10732 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b71 : ¬ v 71 := u9x0 (d10744 v h) (neg2 b6) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b40 : v 40 := u11x0 (d10754 v h) b71 (neg2 b6) b7 b34 b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b89 : v 89 := u9x0 (d10757 v h) (neg2 b6) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b55 : v 55 := u10x0 (d10758 v h) (neg2 b89) (neg2 b40) (neg2 b78) (neg2 b6) b34 (neg2 b42) b49 (neg2 b5) b70
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b62 : ¬ v 62 := u13x0 (d10759 v h) (neg2 b55) (neg2 b89) (neg2 b40) b47 (neg2 b6) b7 b34 b36 (neg2 b42) b49 (neg2 b5) b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b77 : v 77 := u5x2 h.g30.c4951 (neg2 b64) b1 b84 b91
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d10761 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 78 ∨ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b57 : ¬ v 57 := u5x0 h.g29.c4777 b1 (neg2 b71) b36 b90
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b29 : v 29 := u5x1 h.g16.c3151 (neg2 b78) (neg2 b54) b62 b69
  have b91 : v 91 := u5x4 h.g30.c4966 (neg2 b64) b1 (neg2 b71) b36
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b35 : v 35 := u5x1 h.g19.c3508 (neg2 b91) (neg2 b54) b34 b70
  have b56 : v 56 := u5x2 h.g8.c1069 (neg2 b91) b7 b6 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b63 : v 63 := u5x3 h.g22.c3934 (neg2 b89) b40 (neg2 b55) b70
  exact u5x5 h.g40.c7370 (neg2 b63) b47 (neg2 b75) b40 (neg2 b89)

end Cached8101.SevenCore
