import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup00

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9129 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 55 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 1 ∨ v 69 ∨ v 34 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u5x1 h.g7.c892 (neg2 b84) b5 b62 b69
  have b35 : v 35 := u4x1 h.g17.c3312 (neg2 b84) b55 b34
  exact u4x4 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7) (neg2 b35)

theorem d9132 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 84 ∨ v 82 ∨ v 32 ∨ v 34 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : ¬ v 56 := u5x0 h.g36.c6698 b46 b32 b82 (neg2 b88)
  have b70 : ¬ v 70 := u5x0 h.g38.c7076 b46 b32 b84 (neg2 b88)
  exact u5x5 h.g18.c3418 (neg2 b88) b32 b56 b34 b70

theorem d9134 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ v 68 ∨ v 32 ∨ v 54 ∨ ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u9x0 (d9127 v h) b54 (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b75 : ¬ v 75 := u5x0 h.g5.c631 b5 b54 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b84 : ¬ v 84 := u8x0 (d9129 v h) b55 b5 (neg2 b29) (neg2 b1) b69 b34 b62
  have b46 : v 46 := u6x0 (d9132 v h) b84 b82 b32 b34 (neg2 b88)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  exact u5x5 h.g18.c3418 (neg2 b88) b32 b56 b34 b70

theorem d9135 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 68 ∨ v 32 ∨ v 54 ∨ ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b5 : v 5 := u12x0 (d9134 v h) (neg2 b29) b68 b32 b54 (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b70 : v 70 := u5x4 h.g18.c3436 (neg2 b88) b32 b33 b34
  have b43 : v 43 := u5x1 h.g31.c5120 (neg2 b70) b77 b36 (neg2 b85)
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  exact u4x4 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5) (neg2 b47)

theorem d9136 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 32 ∨ ¬ v 1 ∨ v 69 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4544 b29 b36 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4517 b29 b36 (neg2 b85)
  have b18 : ¬ v 18 := u4x3 h.g0.c24 (neg2 b1) (neg2 b15) (neg2 b4)
  have b11 : ¬ v 11 := u4x3 h.g0.c3 (neg2 b1) (neg2 b8) (neg2 b4)
  have b80 : v 80 := u4x2 h.g35.c6509 b18 b32 (neg2 b88)
  have b79 : v 79 := u4x2 h.g35.c6482 b11 b32 (neg2 b88)
  have b31 : v 31 := u5x1 h.g16.c3196 (neg2 b80) b55 b62 b69
  have b3 : v 3 := u5x1 h.g6.c766 (neg2 b80) b55 b62 b69
  have b30 : v 30 := u5x1 h.g16.c3175 (neg2 b79) b55 b34 b69
  have b2 : v 2 := u5x1 h.g6.c739 (neg2 b79) b55 b62 b69
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b3) (neg2 b31)

theorem d9137 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 54 ∨ ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b29 : v 29 := u9x0 (d9136 v h) b32 (neg2 b1) b69 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u11x1 (d9135 v h) (neg2 b29) b32 b54 (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b33 : v 33 := u4x1 h.g16.c3140 b32 b34 (neg2 b68)
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b28 : v 28 := u5x1 h.g14.c2827 (neg2 b84) (neg2 b53) b62 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b7 : v 7 := u5x1 h.g7.c892 (neg2 b84) b5 b62 b69
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  exact u5x5 h.g35.c6617 (neg2 b53) b25 b32 b82 (neg2 b88)

theorem d9138 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 67 ∨ v 11 ∨ v 83 ∨ v 25 ∨ ¬ v 8 ∨ v 68 ∨ ¬ v 22 ∨ v 54 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u4x2 h.g8.c1144 b11 b53 b67
  have b13 : v 13 := u4x2 h.g8.c1150 b11 b53 b67
  have b76 : v 76 := u5x2 h.g36.c6788 (neg2 b60) b25 b83 (neg2 b88)
  have b27 : v 27 := u5x1 h.g13.c2605 (neg2 b76) b54 (neg2 b60) b68
  exact u4x4 h.g1.c152 (neg2 b8) (neg2 b22) (neg2 b13) (neg2 b27)

theorem d9139 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 68 ∨ ¬ v 22 ∨ v 61 ∨ v 54 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x1 h.g5.c649 (neg2 b75) b61 b68
  have b26 : v 26 := u5x1 h.g13.c2575 (neg2 b75) b54 b61 b68
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9140 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b61 : ¬ v 61 := u9x0 (d9127 v h) b54 (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u9x0 (d9137 v h) b54 (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b22 : v 22 := u4x0 h.g27.c4565 b29 b81 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4517 b29 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b83 : ¬ v 83 := u8x0 (d9128 v h) b68 b61 (neg2 b1) b69 b34 b36 (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b11 : ¬ v 11 := u4x3 h.g0.c3 (neg2 b1) (neg2 b8) (neg2 b4)
  have b67 : ¬ v 67 := u5x0 h.g37.c6977 b25 b77 b84 (neg2 b88)
  have b53 : v 53 := u10x0 (d9138 v h) b67 b11 b83 b25 (neg2 b8) b68 (neg2 b22) b54 (neg2 b88)
  have b75 : ¬ v 75 := u6x0 (d9139 v h) b68 (neg2 b22) b61 b54 (neg2 b1)
  have b82 : v 82 := u5x3 h.g35.c6599 (neg2 b53) b25 b75 (neg2 b88)
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d9141 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : v 54 := u8x0 (d9140 v h) (neg2 b1) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g28.c4706 (neg2 b54) b36 (neg2 b85)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b43 : v 43 := u5x1 h.g31.c5120 (neg2 b70) b77 b36 (neg2 b85)
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  have b47 : v 47 := u4x1 h.g26.c4429 (neg2 b82) b62 b69
  exact u4x4 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5) (neg2 b47)

theorem d9142 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 54 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  have b47 : v 47 := u4x1 h.g26.c4429 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  exact u5x5 h.g31.c5120 (neg2 b70) b43 b77 b36 (neg2 b85)

theorem d9143 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 54 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b82 : ¬ v 82 := u9x0 (d9142 v h) (neg2 b54) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b35 : v 35 := u5x4 h.g18.c3456 (neg2 b89) b33 (neg2 b54) b34
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b43 : v 43 := u5x1 h.g31.c5120 (neg2 b70) b77 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b84 : v 84 := u5x3 h.g38.c7058 (neg2 b70) b46 b77 (neg2 b88)
  have b55 : v 55 := u5x2 h.g26.c4465 (neg2 b84) b49 b62 b69
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  exact u4x4 h.g28.c4724 (neg2 b55) b36 (neg2 b71) (neg2 b85)

theorem d9144 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b82 : ¬ v 82 := u9x0 (d9142 v h) (neg2 b54) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b33 : v 33 := u9x0 (d9143 v h) (neg2 b54) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b75 : ¬ v 75 := u4x1 h.g38.c7094 b5 b78 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b57 : ¬ v 57 := u5x0 h.g29.c4772 b1 (neg2 b71) b83 (neg2 b85)
  exact u6x6 (d8590 v h) b36 b1 b57 b75 (neg2 b71) (neg2 b85)

theorem d9145 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 78 ∨ v 5 ∨ v 1 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7094 b5 b78 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b57 : ¬ v 57 := u5x0 h.g29.c4778 b1 (neg2 b71) b36 (neg2 b85)
  exact u6x6 (d8590 v h) b36 b1 b57 b75 (neg2 b71) (neg2 b85)

theorem d9146 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 82 ∨ v 64 ∨ v 1 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u5x0 h.g27.c4583 b1 (neg2 b71) b82 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4778 b1 (neg2 b71) b36 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d9147 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 32 ∨ v 5 ∨ v 54 ∨ v 1 ∨ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b71 : ¬ v 71 := u6x0 (d9146 v h) b82 b64 b1 b36 (neg2 b85)
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b56 : ¬ v 56 := u4x1 h.g23.c4018 b43 (neg2 b63) b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b41 : v 41 := u5x3 h.g21.c3823 (neg2 b85) b36 b56 b70
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  exact u4x4 h.g25.c4255 (neg2 b76) b48 b54 b68

theorem d9148 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 33 ∨ v 46 ∨ ¬ v 32 ∨ v 5 ∨ v 54 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b83 : ¬ v 83 := u5x0 h.g17.c3295 b34 b33 b62 b69
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g38.c7058 b46 b77 b84 (neg2 b88)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b68 : v 68 := u5x4 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61
  have b7 : v 7 := u5x4 h.g5.c633 (neg2 b75) b5 b54 b61
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  exact u5x5 h.g19.c3518 (neg2 b91) b35 b33 b34 (neg2 b68)

theorem d9149 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 5 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b71 : ¬ v 71 := u6x0 (d9146 v h) b82 b64 b1 b36 (neg2 b85)
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b54 : ¬ v 54 := u8x0 (d9144 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b43 : v 43 := u11x0 (d9147 v h) (neg2 b32) b5 b54 b1 b77 b34 b62 (neg2 b4) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b83 : ¬ v 83 := u5x0 h.g17.c3295 b34 b33 b62 b69
  have b57 : v 57 := u12x0 (d9148 v h) b33 b46 (neg2 b32) b5 b54 b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b7 : v 7 := u5x4 h.g7.c924 (neg2 b85) b1 b5 (neg2 b57)
  have b90 : v 90 := u5x4 h.g39.c7210 (neg2 b57) b5 b33 b83
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  exact u4x4 h.g18.c3492 (neg2 b90) b34 b33 b35

theorem d9150 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 39 ∨ v 32 ∨ ¬ v 47 ∨ v 5 ∨ v 54 ∨ ¬ v 29 ∨ v 1 ∨ v 77 ∨ v 34 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b7 : v 7 := u5x4 h.g7.c924 (neg2 b85) b1 b5 (neg2 b57)
  have b70 : v 70 := u5x4 h.g7.c922 (neg2 b85) b1 b5 (neg2 b57)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b43 : v 43 := u5x1 h.g31.c5120 (neg2 b70) b77 b36 (neg2 b85)
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  exact u4x4 h.g5.c682 (neg2 b76) b6 b5 b68

theorem d9151 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u8x0 (d9144 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b71 : ¬ v 71 := u6x0 (d9146 v h) b82 b64 b1 b36 (neg2 b85)
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b32 : ¬ v 32 := u9x0 (d9149 v h) b5 (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b57 : ¬ v 57 := u13x0 (d9150 v h) (neg2 b39) b32 (neg2 b47) b5 b54 (neg2 b29) b1 b77 b34 (neg2 b4) b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  have b56 : ¬ v 56 := u5x0 h.g36.c6698 b46 b32 b82 (neg2 b88)
  have b68 : v 68 := u5x4 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61
  exact u5x5 h.g18.c3419 (neg2 b88) b32 b56 b34 (neg2 b68)

theorem d9152 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 84 ∨ v 33 ∨ v 39 ∨ ¬ v 50 ∨ ¬ v 5 ∨ v 54 ∨ v 1 ∨ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b70 : ¬ v 70 := u5x0 h.g38.c7058 b46 b77 b84 (neg2 b88)
  have b6 : v 6 := u5x3 h.g7.c916 (neg2 b85) b1 (neg2 b50) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b63 : v 63 := u5x3 h.g7.c910 (neg2 b85) b1 (neg2 b50) b70
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b76 : v 76 := u5x2 h.g37.c6874 (neg2 b63) b46 b39 b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  exact u4x4 h.g25.c4255 (neg2 b76) b48 b54 b68

theorem d9153 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u8x0 (d9151 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u8x0 (d9144 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b32 : v 32 := u7x2 (d9113 v h) b39 b77 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b47 : ¬ v 47 := u13x0 (d9152 v h) b84 b33 b39 (neg2 b50) (neg2 b5) b54 b1 b77 b34 (neg2 b4) (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u5x0 h.g40.c7311 b33 (neg2 b75) b83 b47
  have b68 : ¬ v 68 := u9x0 (d8940 v h) b47 (neg2 b75) b1 (neg2 b32) b55 (neg2 b4) b84 (neg2 b85)
  exact u5x5 h.g24.c4222 (neg2 b75) b47 b54 b61 b68

theorem d9154 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 26 ∨ ¬ v 76 ∨ ¬ v 5 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b6 : v 6 := u4x1 h.g5.c664 (neg2 b76) b54 b68
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d9155 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 83 ∨ ¬ v 32 ∨ ¬ v 76 ∨ ¬ v 5 ∨ v 54 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b68 : v 68 := u5x0 (d9154 v h) (neg2 b26) (neg2 b76) (neg2 b5) b54
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63
  exact u5x5 h.g24.c4223 (neg2 b75) b47 b54 b61 (neg2 b70)

theorem d9156 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 33 ∨ ¬ v 32 ∨ ¬ v 57 ∨ ¬ v 29 ∨ v 69 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b83 : ¬ v 83 := u5x0 h.g17.c3295 b34 b33 b62 b69
  have b30 : v 30 := u4x0 h.g15.c3086 b33 b34 (neg2 b68)
  have b90 : ¬ v 90 := u4x0 h.g18.c3491 b34 b33 (neg2 b68)
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b3 : ¬ v 3 := u4x0 h.g0.c75 (neg2 b31) (neg2 b4) (neg2 b32)
  have b72 : ¬ v 72 := u5x2 h.g32.c5419 (neg2 b57) b2 b83 b90
  have b73 : ¬ v 73 := u5x2 h.g33.c6067 (neg2 b57) b3 b83 b90
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b11 : ¬ v 11 := u4x2 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b9 : ¬ v 9 := u4x2 h.g1.c169 (neg2 b8) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x2 h.g2.c253 (neg2 b15) (neg2 b29) (neg2 b30)
  have b79 : v 79 := u4x2 h.g35.c6464 b11 b72 (neg2 b88)
  have b12 : v 12 := u5x2 h.g9.c1405 (neg2 b79) b9 b62 b69
  have b19 : v 19 := u5x2 h.g11.c2053 (neg2 b79) b16 b62 b69
  exact u4x4 h.g1.c130 (neg2 b8) (neg2 b15) (neg2 b12) (neg2 b19)

theorem d9157 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 76 ∨ ¬ v 57 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 29 ∨ v 69 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b83 : ¬ v 83 := u5x0 h.g17.c3295 b34 b33 b62 b69
  have b47 : v 47 := u11x0 (d9155 v h) b83 (neg2 b32) (neg2 b76) (neg2 b5) b54 b62 (neg2 b4) b81 b36 (neg2 b85)
  have b68 : ¬ v 68 := u11x0 (d9156 v h) b33 (neg2 b32) (neg2 b57) (neg2 b29) b69 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u4x1 h.g25.c4255 (neg2 b76) b54 b68
  have b6 : v 6 := u4x1 h.g5.c664 (neg2 b76) b54 b68
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d9158 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : ¬ v 54 := u8x0 (d9144 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : v 5 := u8x0 (d9151 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b57 : v 57 := u8x0 (d9153 v h) (neg2 b29) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b32 : ¬ v 32 := u12x0 (d9157 v h) (neg2 b76) (neg2 b57) (neg2 b5) b54 (neg2 b29) b69 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b68 : v 68 := u9x1 (d9114 v h) b1 b54 b40 (neg2 b39) b77 (neg2 b4) b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b7 : v 7 := u4x3 h.g5.c666 (neg2 b76) b6 b54
  have b28 : v 28 := u5x1 h.g14.c2827 (neg2 b84) (neg2 b53) b62 b69
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b82 : v 82 := u5x3 h.g35.c6617 (neg2 b53) b25 b32 (neg2 b88)
  exact u5x5 h.g14.c2773 (neg2 b82) b26 (neg2 b53) b62 b69

theorem d9159 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b1 : ¬ v 1 := u7x0 (d9141 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b29 : ¬ v 29 := u7x0 (d9158 v h) b77 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4598 b1 b29 b36 (neg2 b85)
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d9160 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 77 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u4x0 h.g27.c4565 b29 b81 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4544 b29 b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b28 : v 28 := u5x1 h.g13.c2629 (neg2 b77) b54 b61 b68
  have b21 : v 21 := u5x1 h.g11.c1981 (neg2 b77) b54 b61 b68
  exact u4x4 h.g2.c237 (neg2 b15) (neg2 b22) (neg2 b21) (neg2 b28)

theorem d9161 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 15 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u4x1 h.g5.c687 (neg2 b77) b54 b61
  have b42 : v 42 := u4x1 h.g21.c3792 (neg2 b77) b54 b61
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b74 : v 74 := u6x4 (d8665 v h) (neg2 b15) (neg2 b42) (neg2 b21) (neg2 b28) (neg2 b85)
  exact u5x5 h.g13.c2548 (neg2 b74) b25 b54 b61 b68

theorem d9162 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 21 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b18 : ¬ v 18 := u4x1 h.g0.c39 (neg2 b4) (neg2 b7) (neg2 b21)
  have b27 : v 27 := u5x3 h.g13.c2554 (neg2 b74) b25 b54 b68
  have b20 : v 20 := u5x3 h.g10.c1906 (neg2 b74) b18 b54 b68
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d9163 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 6 ∨ ¬ v 74 ∨ ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 15 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b18 : v 18 := u5x1 h.g10.c1906 (neg2 b74) b54 b20 b68
  have b76 : ¬ v 76 := u4x0 h.g11.c1960 b20 b54 b68
  have b32 : ¬ v 32 := u4x3 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b18)
  have b83 : v 83 := u5x3 h.g36.c6815 (neg2 b61) b32 b76 (neg2 b88)
  have b39 : v 39 := u5x3 h.g36.c6821 (neg2 b61) b32 b76 (neg2 b88)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g2.c291 (neg2 b18) (neg2 b39) (neg2 b21)
  exact u5x5 h.g21.c3805 (neg2 b77) b42 (neg2 b55) b41 b68

theorem d9164 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 15 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u8x0 (d9161 v h) (neg2 b15) (neg2 b28) b54 b68 (neg2 b77) (neg2 b4) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b22 : ¬ v 22 := u4x1 h.g2.c237 (neg2 b15) (neg2 b21) (neg2 b28)
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b7 : ¬ v 7 := u7x0 (d9162 v h) (neg2 b74) (neg2 b21) (neg2 b28) b54 b68 (neg2 b4)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b20 : v 20 := u13x0 (d9163 v h) (neg2 b6) (neg2 b74) (neg2 b21) (neg2 b61) (neg2 b15) b54 b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b27 : ¬ v 27 := u4x1 h.g2.c252 (neg2 b20) (neg2 b21) (neg2 b28)
  have b39 : v 39 := u4x2 h.g35.c6506 b18 (neg2 b74) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b25 : v 25 := u5x1 h.g13.c2554 (neg2 b74) b54 b27 b68
  have b42 : v 42 := u4x2 h.g48.c8485 (neg2 b61) b35 b90
  exact u4x4 h.g3.c354 (neg2 b25) (neg2 b39) (neg2 b28) (neg2 b42)

theorem d9165 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 7 ∨ v 21 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b39 : v 39 := u4x2 h.g35.c6506 b18 (neg2 b74) (neg2 b88)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b42 : v 42 := u4x1 h.g21.c3798 (neg2 b77) b54 b41
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  have b60 : ¬ v 60 := u5x3 h.g13.c2551 (neg2 b74) b25 b54 b68
  have b53 : v 53 := u4x1 h.g10.c1794 b18 b60 b21
  have b19 : v 19 := u4x1 h.g10.c1812 b18 b60 b21
  have b82 : v 82 := u5x3 h.g35.c6608 (neg2 b53) b25 (neg2 b74) (neg2 b88)
  have b5 : ¬ v 5 := u4x0 h.g0.c40 (neg2 b19) (neg2 b6) (neg2 b20)
  exact u4x4 h.g6.c840 (neg2 b82) b5 b62 b7

theorem d9166 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 15 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b21 : ¬ v 21 := u12x0 (d9164 v h) (neg2 b15) (neg2 b28) b54 b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b61 : v 61 := u8x0 (d9161 v h) (neg2 b15) (neg2 b28) b54 b68 (neg2 b77) (neg2 b4) (neg2 b85)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b74 : ¬ v 74 := u10x0 (d9165 v h) b7 b21 (neg2 b28) b54 b68 (neg2 b77) b62 (neg2 b4) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b27 : ¬ v 27 := u4x3 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b20)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b76 : ¬ v 76 := u4x0 h.g13.c2608 b27 b54 b68
  have b83 : v 83 := u5x3 h.g48.c8470 (neg2 b61) b35 (neg2 b77) b90
  have b43 : ¬ v 43 := u4x1 h.g2.c299 (neg2 b15) (neg2 b20) (neg2 b48)
  have b33 : v 33 := u4x2 h.g17.c3303 (neg2 b83) b34 b35
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  exact u5x5 h.g12.c2298 (neg2 b88) b18 b19 b63 b21

theorem d9167 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 20 ∨ ¬ v 61 ∨ ¬ v 15 ∨ ¬ v 28 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b27 : ¬ v 27 := u4x3 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b20)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b83 : v 83 := u5x3 h.g48.c8470 (neg2 b61) b35 (neg2 b77) b90
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b33 : v 33 := u4x2 h.g17.c3303 (neg2 b83) b34 b35
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  exact u4x4 h.g13.c2599 (neg2 b75) b26 b27 b68

theorem d9168 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 35 ∨ ¬ v 74 ∨ ¬ v 7 ∨ ¬ v 61 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u5x3 h.g48.c8470 (neg2 b61) b35 (neg2 b77) b90
  have b42 : v 42 := u4x2 h.g48.c8485 (neg2 b61) b35 b90
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u4x4 h.g36.c6668 (neg2 b55) b39 (neg2 b74) (neg2 b88)

theorem d9169 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 71 ∨ v 6 ∨ v 60 ∨ ¬ v 74 ∨ ¬ v 7 ∨ v 21 ∨ ¬ v 61 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b90 : v 90 := u9x0 (d9168 v h) b35 (neg2 b74) (neg2 b7) (neg2 b61) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b83 : ¬ v 83 := u4x2 h.g42.c7574 b6 b71 (neg2 b90)
  have b33 : v 33 := u4x2 h.g18.c3492 (neg2 b90) b34 b35
  have b32 : v 32 := u4x1 h.g36.c6833 (neg2 b61) b83 (neg2 b88)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  exact u4x4 h.g10.c1812 b18 b19 b60 b21

theorem d9170 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b61 : v 61 := u8x0 (d9161 v h) (neg2 b15) (neg2 b28) b54 b68 (neg2 b77) (neg2 b4) (neg2 b85)
  have b21 : ¬ v 21 := u12x0 (d9164 v h) (neg2 b15) (neg2 b28) b54 b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b7 : v 7 := u10x0 (d9166 v h) (neg2 b15) (neg2 b28) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b74 : v 74 := u11x0 (d9167 v h) (neg2 b20) (neg2 b61) (neg2 b15) (neg2 b28) b68 (neg2 b77) b34 b81 b36 (neg2 b85)
  have b27 : v 27 := u5x3 h.g13.c2554 (neg2 b74) b25 b54 b68
  have b60 : ¬ v 60 := u5x3 h.g13.c2551 (neg2 b74) b25 b54 b68
  have b22 : ¬ v 22 := u4x1 h.g2.c236 (neg2 b15) (neg2 b20) (neg2 b27)
  have b6 : ¬ v 6 := u4x0 h.g0.c63 (neg2 b27) (neg2 b7) (neg2 b28)
  have b71 : ¬ v 71 := u4x1 h.g27.c4556 b22 b81 (neg2 b85)
  have b35 : v 35 := u14x0 (d9169 v h) b71 b6 b60 (neg2 b74) (neg2 b7) b21 (neg2 b61) (neg2 b15) (neg2 b29) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b39 : v 39 := u4x2 h.g37.c6839 (neg2 b61) b32 (neg2 b88)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b48 : v 48 := u4x3 h.g42.c7593 b6 b34 (neg2 b83)
  have b49 : v 49 := u4x3 h.g46.c8127 b21 (neg2 b77) b42
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9171 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 83 ∨ ¬ v 35 ∨ ¬ v 61 ∨ ¬ v 74 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b21 : ¬ v 21 := u7x2 (d9162 v h) (neg2 b7) (neg2 b74) (neg2 b28) b54 b68 (neg2 b4)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b27 : v 27 := u5x3 h.g13.c2554 (neg2 b74) b25 b54 b68
  have b39 : v 39 := u4x2 h.g37.c6839 (neg2 b61) b32 (neg2 b88)
  have b6 : ¬ v 6 := u4x0 h.g0.c63 (neg2 b27) (neg2 b7) (neg2 b28)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b48 : v 48 := u4x3 h.g42.c7593 b6 b34 (neg2 b83)
  have b49 : v 49 := u4x3 h.g46.c8127 b21 (neg2 b77) b42
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9172 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 35 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b21 : v 21 := u10x2 (d9165 v h) (neg2 b74) b7 (neg2 b28) b54 b68 (neg2 b77) b62 (neg2 b4) (neg2 b88)
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b27 : ¬ v 27 := u4x1 h.g2.c252 (neg2 b20) (neg2 b21) (neg2 b28)
  have b80 : v 80 := u4x2 h.g35.c6500 b18 (neg2 b74) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b24 : v 24 := u5x1 h.g12.c2527 (neg2 b73) b54 b27 b68
  have b31 : v 31 := u4x1 h.g34.c6187 (neg2 b61) (neg2 b80) b90
  exact u4x4 h.g2.c330 (neg2 b24) (neg2 b31) (neg2 b28) (neg2 b35)

theorem d9173 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 61 ∨ ¬ v 88 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u15x0 (d9172 v h) (neg2 b35) (neg2 b61) (neg2 b20) (neg2 b74) (neg2 b73) (neg2 b28) b54 b68 (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u12x1 (d9171 v h) (neg2 b7) (neg2 b35) (neg2 b61) (neg2 b74) (neg2 b28) b54 b68 (neg2 b77) b34 (neg2 b4) (neg2 b88)
  exact u4x4 h.g36.c6833 (neg2 b61) b32 b83 (neg2 b88)

theorem d9174 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 35 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : v 49 := u4x3 h.g48.c8481 (neg2 b61) b35 b83
  have b90 : v 90 := u4x3 h.g48.c8479 (neg2 b61) b35 b83
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b27 : v 27 := u4x0 h.g43.c7670 b34 b81 (neg2 b90)
  have b21 : ¬ v 21 := u4x2 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b28)
  have b48 : ¬ v 48 := u4x1 h.g3.c378 (neg2 b27) (neg2 b28) (neg2 b49)
  have b7 : v 7 := u10x1 (d9165 v h) (neg2 b74) b21 (neg2 b28) b54 b68 (neg2 b77) b62 (neg2 b4) (neg2 b88)
  have b46 : v 46 := u5x1 h.g24.c4210 (neg2 b74) (neg2 b56) b48 b68
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d9175 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 83 ∨ v 35 ∨ ¬ v 61 ∨ ¬ v 74 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b39 : v 39 := u4x1 h.g36.c6668 (neg2 b55) (neg2 b74) (neg2 b88)
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b90 : v 90 := u9x0 (d9168 v h) b35 (neg2 b74) (neg2 b7) (neg2 b61) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b27 : v 27 := u5x3 h.g13.c2554 (neg2 b74) b25 b54 b68
  have b76 : ¬ v 76 := u5x0 (d8542 v h) (neg2 b28) (neg2 b7) (neg2 b83) (neg2 b90)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b48 : v 48 := u5x1 h.g44.c7862 (neg2 b56) b34 (neg2 b83) (neg2 b90)
  have b49 : v 49 := u5x4 h.g48.c8469 (neg2 b61) b35 b76 b42
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9176 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : ¬ v 35 := u14x0 (d9173 v h) (neg2 b61) (neg2 b88) (neg2 b20) (neg2 b74) (neg2 b73) (neg2 b28) b54 b68 (neg2 b77) b34 b62 (neg2 b4) b81
  have b83 : v 83 := u14x0 (d9174 v h) b35 (neg2 b61) (neg2 b20) (neg2 b74) (neg2 b28) b54 b68 (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b39 : v 39 := u4x1 h.g36.c6668 (neg2 b55) (neg2 b74) (neg2 b88)
  have b7 : ¬ v 7 := u12x0 (d9175 v h) (neg2 b83) b35 (neg2 b61) (neg2 b74) (neg2 b28) b54 b68 (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b21 : v 21 := u10x2 (d9165 v h) (neg2 b74) b7 (neg2 b28) b54 b68 (neg2 b77) b62 (neg2 b4) (neg2 b88)
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b27 : ¬ v 27 := u4x1 h.g2.c252 (neg2 b20) (neg2 b21) (neg2 b28)
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  exact u5x5 h.g13.c2554 (neg2 b74) b25 b54 b27 b68

theorem d9177 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 74 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u4x1 h.g5.c687 (neg2 b77) b54 b61
  have b25 : v 25 := u5x1 h.g13.c2548 (neg2 b74) b54 b61 b68
  exact u4x4 h.g0.c60 (neg2 b4) (neg2 b25) (neg2 b7) (neg2 b28)

theorem d9178 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u9x0 (d9170 v h) (neg2 b28) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b61 : v 61 := u7x0 (d9177 v h) (neg2 b74) (neg2 b28) b54 b68 (neg2 b77) (neg2 b4)
  have b20 : ¬ v 20 := u14x1 (d9176 v h) (neg2 b61) (neg2 b74) (neg2 b73) (neg2 b28) b54 b68 (neg2 b77) b34 b62 (neg2 b4) b81 b36 (neg2 b88)
  have b18 : v 18 := u5x1 h.g10.c1906 (neg2 b74) b54 b20 b68
  have b21 : v 21 := u5x1 h.g11.c1987 (neg2 b77) b54 b20 b68
  have b76 : ¬ v 76 := u4x0 h.g11.c1960 b20 b54 b68
  have b17 : v 17 := u5x1 h.g10.c1879 (neg2 b73) b54 b20 b68
  have b7 : ¬ v 7 := u7x0 (d9162 v h) (neg2 b74) (neg2 b21) (neg2 b28) b54 b68 (neg2 b4)
  have b59 : ¬ v 59 := u5x0 h.g29.c4823 b15 b76 b36 (neg2 b85)
  have b3 : ¬ v 3 := u4x0 h.g0.c33 (neg2 b17) (neg2 b4) (neg2 b18)
  have b5 : v 5 := u4x1 h.g4.c489 b3 b59 b7
  have b52 : v 52 := u4x1 h.g4.c471 b3 b59 b7
  have b19 : ¬ v 19 := u4x3 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b5)
  have b75 : v 75 := u5x2 h.g28.c4634 (neg2 b52) b15 b36 (neg2 b85)
  exact u5x5 h.g10.c1942 (neg2 b75) b19 (neg2 b52) b20 b68

theorem d9179 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 61 ∨ v 35 ∨ v 74 ∨ ¬ v 73 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : v 21 := u5x1 h.g11.c1987 (neg2 b77) b54 b20 b68
  have b17 : v 17 := u5x1 h.g10.c1879 (neg2 b73) b54 b20 b68
  have b24 : ¬ v 24 := u4x1 h.g2.c246 (neg2 b17) (neg2 b21) (neg2 b28)
  have b87 : ¬ v 87 := u4x3 h.g33.c5843 b24 b74 b81
  have b45 : v 45 := u4x3 h.g33.c5844 b24 b74 b81
  have b83 : ¬ v 83 := u4x2 h.g42.c7645 b20 b34 b87
  have b49 : ¬ v 49 := u4x3 h.g2.c309 (neg2 b17) (neg2 b45) (neg2 b21)
  exact u4x4 h.g48.c8481 (neg2 b61) b35 b83 b49

theorem d9180 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 61 ∨ ¬ v 22 ∨ v 74 ∨ ¬ v 73 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b76 : ¬ v 76 := u4x0 h.g13.c2608 b27 b54 b68
  have b24 : v 24 := u5x1 h.g12.c2527 (neg2 b73) b54 b27 b68
  have b42 : v 42 := u4x2 h.g48.c8485 (neg2 b61) b35 b90
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  have b38 : ¬ v 38 := u4x1 h.g3.c351 (neg2 b24) (neg2 b28) (neg2 b42)
  exact u5x5 h.g34.c6172 (neg2 b61) b31 b76 b38 b90

theorem d9181 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 21 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 22 ∨ v 15 ∨ v 54 ∨ ¬ v 77 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b1 : ¬ v 1 := u4x0 h.g0.c47 (neg2 b22) (neg2 b6) (neg2 b27)
  have b50 : v 50 := u4x1 h.g10.c1740 b15 b57 b21
  have b19 : v 19 := u4x1 h.g10.c1758 b15 b57 b21
  have b78 : ¬ v 78 := u5x0 h.g6.c723 b1 (neg2 b50) b62 b7
  have b5 : ¬ v 5 := u4x0 h.g0.c40 (neg2 b19) (neg2 b6) (neg2 b20)
  have b89 : ¬ v 89 := u6x0 (d9145 v h) b78 b5 b1 b36 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  exact u5x5 h.g46.c8173 (neg2 b50) b7 (neg2 b77) b82 b89

theorem d9182 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 74 ∨ v 15 ∨ ¬ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b20 : v 20 := u11x0 (d9179 v h) (neg2 b61) b35 b74 (neg2 b73) (neg2 b28) b54 b68 (neg2 b77) b34 b81
  have b27 : v 27 := u10x0 (d9180 v h) (neg2 b61) (neg2 b22) b74 (neg2 b73) (neg2 b28) b54 b68 (neg2 b29) b81
  have b21 : ¬ v 21 := u4x2 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b28)
  have b59 : ¬ v 59 := u5x3 h.g11.c1984 (neg2 b77) b21 b54 b68
  have b7 : v 7 := u11x0 (d9181 v h) b21 (neg2 b27) (neg2 b20) (neg2 b22) b15 b54 (neg2 b77) b62 b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x0 h.g0.c63 (neg2 b27) (neg2 b7) (neg2 b28)
  have b1 : ¬ v 1 := u4x0 h.g0.c48 (neg2 b22) (neg2 b7) (neg2 b28)
  have b76 : ¬ v 76 := u4x0 h.g5.c664 b6 b54 b68
  have b3 : v 3 := u5x1 h.g5.c583 (neg2 b73) b54 b6 b68
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b24 : ¬ v 24 := u4x1 h.g0.c57 (neg2 b3) (neg2 b7) (neg2 b28)
  have b5 : v 5 := u7x2 (d8967 v h) b6 b57 b68 b1 b36 (neg2 b85)
  have b52 : ¬ v 52 := u4x1 h.g10.c1749 b15 b57 b21
  have b45 : v 45 := u4x3 h.g33.c5844 b24 b74 b81
  have b60 : ¬ v 60 := u5x3 h.g12.c2524 (neg2 b73) b24 b54 b68
  have b67 : ¬ v 67 := u4x3 h.g12.c2441 b24 b52 b59
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4)
  exact u4x4 h.g23.c4105 b46 b47 b60 b67

theorem d9183 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b15 : ¬ v 15 := u9x0 (d9170 v h) (neg2 b28) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b74 : ¬ v 74 := u9x0 (d9178 v h) (neg2 b28) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u13x0 (d9182 v h) b74 b15 (neg2 b28) b54 b68 (neg2 b77) b34 b62 (neg2 b4) b81 b36 (neg2 b85)
  have b49 : v 49 := u4x1 h.g25.c4278 (neg2 b77) b54 b61
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b17 : v 17 := u5x1 h.g10.c1873 (neg2 b73) b54 b61 b68
  have b45 : v 45 := u5x1 h.g24.c4168 (neg2 b73) b54 b61 b68
  exact u4x4 h.g2.c309 (neg2 b17) (neg2 b45) (neg2 b21) (neg2 b49)

theorem d9184 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 45 ∨ ¬ v 21 ∨ ¬ v 73 ∨ ¬ v 49 ∨ v 54 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u4x0 h.g2.c309 (neg2 b45) (neg2 b21) (neg2 b49)
  have b20 : v 20 := u5x3 h.g10.c1879 (neg2 b73) b17 b54 b68
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g0.c42 (neg2 b20) (neg2 b7) (neg2 b21)
  exact u5x5 h.g5.c583 (neg2 b73) b3 b54 b6 b68

theorem d9185 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 18 ∨ ¬ v 6 ∨ v 7 ∨ v 59 ∨ v 15 ∨ ¬ v 27 ∨ v 60 ∨ v 91 ∨ v 28 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u4x1 h.g4.c489 b3 b59 b7
  have b52 : v 52 := u4x1 h.g4.c471 b3 b59 b7
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b67 : v 67 := u4x3 h.g10.c1801 b18 (neg2 b52) b60
  have b75 : v 75 := u5x2 h.g28.c4634 (neg2 b52) b15 b36 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g14.c2838 b28 b26 b62
  exact u5x5 h.g41.c7471 (neg2 b67) b26 (neg2 b75) b84 b91

theorem d9186 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 61 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b83 : ¬ v 83 := u5x0 h.g17.c3300 b34 b33 (neg2 b61) b35
  have b90 : ¬ v 90 := u5x0 h.g18.c3489 b34 b33 (neg2 b61) b35
  exact u5x5 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b83 b90

theorem d9187 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 15 ∨ ¬ v 21 ∨ ¬ v 73 ∨ ¬ v 49 ∨ v 91 ∨ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b60 : ¬ v 60 := u5x3 h.g13.c2632 (neg2 b77) b28 b54 b68
  have b17 : ¬ v 17 := u4x0 h.g2.c309 (neg2 b45) (neg2 b21) (neg2 b49)
  have b59 : ¬ v 59 := u5x3 h.g10.c1876 (neg2 b73) b17 b54 b68
  have b20 : v 20 := u5x3 h.g10.c1879 (neg2 b73) b17 b54 b68
  have b7 : ¬ v 7 := u7x0 (d9184 v h) (neg2 b45) (neg2 b21) (neg2 b73) (neg2 b49) b54 b68
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b3 : v 3 := u13x0 (d9185 v h) b18 (neg2 b6) b7 b59 b15 (neg2 b27) b60 b91 b28 b62 b36 (neg2 b85)
  have b24 : ¬ v 24 := u4x1 h.g0.c56 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : v 26 := u4x1 h.g12.c2460 b24 b59 b28
  have b52 : v 52 := u4x1 h.g12.c2442 b24 b59 b28
  have b5 : ¬ v 5 := u4x0 h.g0.c61 (neg2 b26) (neg2 b6) (neg2 b27)
  have b75 : v 75 := u5x2 h.g28.c4634 (neg2 b52) b15 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g10.c1747 b15 (neg2 b52) b57
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  exact u5x5 h.g40.c7390 (neg2 b64) b5 (neg2 b75) b84 b91

theorem d9188 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 21 ∨ ¬ v 73 ∨ ¬ v 22 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 49 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b48 : v 48 := u5x3 h.g24.c4174 (neg2 b73) b45 b54 b68
  have b24 : v 24 := u4x0 h.g33.c5844 b74 b81 b45
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  have b17 : v 17 := u5x1 h.g10.c1879 (neg2 b73) b54 b20 b68
  have b38 : v 38 := u5x3 h.g34.c6183 (neg2 b61) b31 (neg2 b73) b45
  have b41 : ¬ v 41 := u4x3 h.g3.c350 (neg2 b24) (neg2 b38) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g2.c288 (neg2 b17) (neg2 b38) (neg2 b21)
  exact u4x4 h.g21.c3798 (neg2 b77) b42 b54 b41

theorem d9189 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 73 ∨ v 74 ∨ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b61 : v 61 := u4x3 h.g13.c2631 (neg2 b77) b28 b54
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b45 : v 45 := u13x0 (d9188 v h) (neg2 b21) (neg2 b73) (neg2 b22) b74 (neg2 b27) (neg2 b61) (neg2 b49) b54 b68 (neg2 b29) (neg2 b77) b81
  have b17 : ¬ v 17 := u4x0 h.g2.c309 (neg2 b45) (neg2 b21) (neg2 b49)
  have b15 : v 15 := u14x1 (d9187 v h) (neg2 b45) (neg2 b21) (neg2 b73) (neg2 b49) b91 b28 b54 b68 (neg2 b77) b62 (neg2 b4) b36 (neg2 b85)
  have b20 : v 20 := u5x3 h.g10.c1879 (neg2 b73) b17 b54 b68
  exact u4x4 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b20) (neg2 b27)

theorem d9190 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 59 ∨ ¬ v 20 ∨ v 21 ∨ ¬ v 73 ∨ ¬ v 22 ∨ ¬ v 27 ∨ v 60 ∨ v 91 ∨ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b15 : ¬ v 15 := u4x0 h.g2.c236 (neg2 b22) (neg2 b20) (neg2 b27)
  have b6 : v 6 := u5x3 h.g5.c583 (neg2 b73) b3 b54 b68
  have b57 : ¬ v 57 := u5x3 h.g5.c580 (neg2 b73) b3 b54 b68
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b50 : v 50 := u4x1 h.g10.c1740 b15 b57 b21
  have b52 : ¬ v 52 := u4x1 h.g10.c1749 b15 b57 b21
  have b53 : v 53 := u4x1 h.g10.c1794 b18 b60 b21
  have b66 : v 66 := u4x3 h.g4.c478 b3 (neg2 b50) b59
  have b24 : v 24 := u4x0 h.g12.c2442 b52 b59 b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2829 b28 (neg2 b53) b62
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  have b17 : ¬ v 17 := u4x0 h.g2.c245 (neg2 b24) (neg2 b20) (neg2 b27)
  exact u5x5 h.g34.c6319 (neg2 b66) b17 b31 b84 b91

theorem d9191 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 74 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b60 : ¬ v 60 := u5x3 h.g13.c2632 (neg2 b77) b28 b54 b68
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b21 : ¬ v 21 := u12x0 (d9189 v h) (neg2 b73) b74 b28 b54 b68 (neg2 b77) b62 (neg2 b4) b81 b36 (neg2 b85)
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b59 : ¬ v 59 := u5x3 h.g11.c1984 (neg2 b77) b21 b54 b68
  have b15 : ¬ v 15 := u4x0 h.g2.c236 (neg2 b22) (neg2 b20) (neg2 b27)
  have b7 : v 7 := u11x0 (d9181 v h) b21 (neg2 b27) (neg2 b20) (neg2 b22) b15 b54 (neg2 b77) b62 b36 (neg2 b85)
  have b3 : v 3 := u15x0 (d9190 v h) b59 (neg2 b20) b21 (neg2 b73) (neg2 b22) (neg2 b27) b60 b91 b28 b54 b68 (neg2 b29) b62 (neg2 b4)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b63 : ¬ v 63 := u5x3 h.g24.c4171 (neg2 b73) b45 b54 b68
  have b24 : v 24 := u4x0 h.g33.c5844 b74 b81 b45
  have b19 : v 19 := u5x2 h.g11.c2217 (neg2 b85) b15 b63 b21
  have b25 : ¬ v 25 := u4x3 h.g0.c54 (neg2 b3) (neg2 b24) (neg2 b4)
  have b26 : ¬ v 26 := u4x1 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b27)
  exact u5x5 h.g14.c2946 (neg2 b88) b25 b26 b63 b28

theorem d9192 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 63 ∨ v 35 ∨ v 20 ∨ v 74 ∨ ¬ v 61 ∨ ¬ v 29 ∨ v 34 ∨ v 62 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b24 : v 24 := u4x0 h.g33.c5844 b74 b81 b45
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  have b83 : v 83 := u4x2 h.g34.c6186 (neg2 b61) b31 b45
  have b52 : v 52 := u4x1 h.g15.c3093 b31 (neg2 b61) b35
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b69 : v 69 := u5x4 h.g11.c2152 (neg2 b83) b20 (neg2 b52) b62
  exact u5x5 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63 (neg2 b69)

theorem d9193 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 17 ∨ ¬ v 45 ∨ v 35 ∨ ¬ v 15 ∨ v 73 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 29 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : ¬ v 20 := u4x2 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g3.c371 (neg2 b24) (neg2 b45) (neg2 b27)
  have b52 : v 52 := u4x1 h.g15.c3093 b31 (neg2 b61) b35
  have b33 : v 33 := u4x1 h.g15.c3111 b31 (neg2 b61) b35
  have b80 : v 80 := u4x2 h.g42.c7626 b20 b73 b48
  have b82 : v 82 := u5x3 h.g43.c7752 (neg2 b52) b20 b34 b48
  have b89 : v 89 := u5x4 h.g33.c5944 (neg2 b52) b17 b31 (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  exact u4x4 h.g38.c7142 b19 b73 (neg2 b82) (neg2 b89)

theorem d9194 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b61 : v 61 := u4x3 h.g13.c2631 (neg2 b77) b28 b54
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b73 : ¬ v 73 := u9x0 (d9191 v h) b74 b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b20 : ¬ v 20 := u4x2 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b27)
  have b21 : v 21 := u5x1 h.g11.c1987 (neg2 b77) b54 b20 b68
  have b76 : ¬ v 76 := u4x0 h.g11.c1960 b20 b54 b68
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b45 : v 45 := u12x0 (d9192 v h) b63 b35 b20 b74 (neg2 b61) (neg2 b29) b34 b62 b81 b36 (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c309 (neg2 b45) (neg2 b21) (neg2 b49)
  have b24 : ¬ v 24 := u11x0 (d9193 v h) b17 (neg2 b45) b35 (neg2 b15) b73 (neg2 b22) (neg2 b27) (neg2 b61) (neg2 b29) b34
  have b87 : ¬ v 87 := u4x3 h.g33.c5843 b24 b74 b81
  have b80 : v 80 := u4x2 h.g42.c7642 b20 b34 b87
  have b83 : ¬ v 83 := u4x2 h.g42.c7645 b20 b34 b87
  have b26 : v 26 := u5x2 h.g13.c2730 (neg2 b80) b24 b62 b28
  have b90 : v 90 := u4x3 h.g48.c8479 (neg2 b61) b35 b83
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26)
  exact u4x4 h.g18.c3492 (neg2 b90) b34 b33 b35

theorem d9195 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 21 ∨ ¬ v 15 ∨ ¬ v 74 ∨ ¬ v 61 ∨ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u5x1 h.g10.c1906 (neg2 b74) b54 b20 b68
  have b6 : ¬ v 6 := u13x1 (d9163 v h) b20 (neg2 b74) (neg2 b21) (neg2 b61) (neg2 b15) b54 b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c39 (neg2 b4) (neg2 b18) (neg2 b21)
  exact u4x4 h.g5.c693 (neg2 b77) b7 b54 b6

theorem d9196 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 15 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u8x0 (d9194 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b61 : v 61 := u4x3 h.g13.c2631 (neg2 b77) b28 b54
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b20 : v 20 := u12x0 (d9195 v h) (neg2 b21) (neg2 b15) (neg2 b74) (neg2 b61) b54 b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) (neg2 b88)
  have b48 : ¬ v 48 := u4x1 h.g2.c315 (neg2 b20) (neg2 b21) (neg2 b49)
  have b22 : ¬ v 22 := u4x1 h.g2.c236 (neg2 b15) (neg2 b20) (neg2 b27)
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b46 : v 46 := u5x1 h.g24.c4201 (neg2 b74) b54 b48 b68
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b49)
  have b18 : ¬ v 18 := u4x0 h.g2.c312 (neg2 b46) (neg2 b21) (neg2 b49)
  have b56 : v 56 := u5x2 h.g14.c2847 (neg2 b85) b22 b63 b28
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b39 : v 39 := u4x2 h.g35.c6506 b18 (neg2 b74) (neg2 b88)
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d9197 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 22 ∨ ¬ v 20 ∨ v 21 ∨ v 60 ∨ v 28 ∨ v 54 ∨ ¬ v 77 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b18 : ¬ v 18 := u4x1 h.g0.c38 (neg2 b4) (neg2 b6) (neg2 b20)
  have b53 : ¬ v 53 := u4x1 h.g12.c2397 b22 b57 b28
  exact u4x4 h.g10.c1794 b18 b53 b60 b21

theorem d9198 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u8x0 (d9194 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b60 : ¬ v 60 := u5x3 h.g13.c2632 (neg2 b77) b28 b54 b68
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b21 : ¬ v 21 := u9x0 (d9196 v h) (neg2 b15) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b22 : ¬ v 22 := u4x1 h.g2.c236 (neg2 b15) (neg2 b20) (neg2 b27)
  have b7 : v 7 := u9x0 (d9197 v h) b22 (neg2 b20) b21 b60 b28 b54 (neg2 b77) (neg2 b4)
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b63 : ¬ v 63 := u5x3 h.g24.c4198 (neg2 b74) b46 b54 b68
  have b26 : v 26 := u5x2 h.g14.c2865 (neg2 b85) b22 b63 b28
  have b56 : v 56 := u5x2 h.g14.c2847 (neg2 b85) b22 b63 b28
  have b19 : ¬ v 19 := u4x0 h.g2.c250 (neg2 b26) (neg2 b20) (neg2 b27)
  have b82 : v 82 := u5x3 h.g36.c6689 (neg2 b56) b46 (neg2 b74) (neg2 b88)
  exact u4x4 h.g11.c2136 (neg2 b82) b19 b62 b21

theorem d9199 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 20 ∨ v 21 ∨ v 15 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 28 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : ¬ v 63 := u5x3 h.g24.c4198 (neg2 b74) b46 b54 b68
  have b19 : v 19 := u5x2 h.g11.c2217 (neg2 b85) b15 b63 b21
  have b56 : v 56 := u5x2 h.g11.c2199 (neg2 b85) b15 b63 b21
  have b26 : ¬ v 26 := u4x1 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b27)
  have b82 : v 82 := u5x3 h.g36.c6689 (neg2 b56) b46 (neg2 b74) (neg2 b88)
  exact u4x4 h.g14.c2784 (neg2 b82) b26 b62 b28

theorem d9200 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u8x0 (d9198 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b74 : v 74 := u8x0 (d9194 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b60 : ¬ v 60 := u5x3 h.g13.c2632 (neg2 b77) b28 b54 b68
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  have b46 : v 46 := u12x0 (d9199 v h) (neg2 b20) b21 b15 (neg2 b74) (neg2 b27) b28 b54 b68 b62 (neg2 b88) (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b49)
  have b22 : ¬ v 22 := u11x4 (d9181 v h) b7 b21 (neg2 b27) (neg2 b20) b15 b54 (neg2 b77) b62 b36 (neg2 b85)
  exact u9x9 (d9197 v h) b7 b22 (neg2 b20) b21 b60 b28 b54 (neg2 b77) (neg2 b4)

theorem d9201 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b28 : ¬ v 28 := u8x0 (d9183 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b74 : v 74 := u8x0 (d9194 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b15 : ¬ v 15 := u8x0 (d9198 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b21 : v 21 := u8x0 (d9200 v h) b54 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b45 : ¬ v 45 := u14x0 (d9187 v h) b15 (neg2 b21) (neg2 b73) (neg2 b49) b91 b28 b54 b68 (neg2 b77) b62 (neg2 b4) b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x3 h.g24.c4171 (neg2 b73) b45 b54 b68
  have b48 : v 48 := u5x3 h.g24.c4174 (neg2 b73) b45 b54 b68
  have b24 : v 24 := u4x0 h.g33.c5853 (neg2 b73) b81 b45
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b18 : v 18 := u5x1 h.g10.c1906 (neg2 b74) b54 b20 b68
  have b76 : ¬ v 76 := u4x0 h.g11.c1960 b20 b54 b68
  have b17 : v 17 := u5x1 h.g10.c1879 (neg2 b73) b54 b20 b68
  have b7 : ¬ v 7 := u4x2 h.g0.c39 (neg2 b4) (neg2 b18) (neg2 b21)
  have b25 : ¬ v 25 := u4x3 h.g2.c243 (neg2 b17) (neg2 b24) (neg2 b18)
  have b59 : ¬ v 59 := u5x0 h.g29.c4823 b15 b76 b36 (neg2 b85)
  have b3 : ¬ v 3 := u4x0 h.g0.c33 (neg2 b17) (neg2 b4) (neg2 b18)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b26 : v 26 := u5x2 h.g14.c2946 (neg2 b88) b25 b63 b28
  have b5 : v 5 := u4x1 h.g4.c489 b3 b59 b7
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d9202 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 63 ∨ v 7 ∨ ¬ v 54 ∨ v 34 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d9203 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 63 ∨ ¬ v 27 ∨ v 7 ∨ v 20 ∨ ¬ v 21 ∨ ¬ v 73 ∨ v 15 ∨ ¬ v 49 ∨ v 91 ∨ v 28 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : v 5 := u6x0 (d9202 v h) b63 b7 (neg2 b54) b34 b62
  have b6 : ¬ v 6 := u4x2 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b27)
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b56 : v 56 := u5x2 h.g14.c2928 (neg2 b88) b25 b63 b28
  have b64 : v 64 := u4x3 h.g10.c1744 b15 b50 b20
  have b66 : ¬ v 66 := u4x3 h.g10.c1745 b15 b50 b20
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  have b17 : ¬ v 17 := u4x0 h.g2.c267 (neg2 b31) (neg2 b21) (neg2 b35)
  have b59 : v 59 := u4x2 h.g23.c4069 b45 (neg2 b56) b66
  exact u5x5 h.g34.c6123 (neg2 b59) b17 (neg2 b73) b83 b45

theorem d9204 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 27 ∨ ¬ v 88 ∨ v 7 ∨ v 20 ∨ ¬ v 21 ∨ ¬ v 73 ∨ v 15 ∨ ¬ v 49 ∨ v 91 ∨ v 28 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : ¬ v 26 := u17x0 (d9203 v h) b63 (neg2 b27) b7 b20 (neg2 b21) (neg2 b73) b15 (neg2 b49) b91 b28 (neg2 b54) (neg2 b77) b34 b62 (neg2 b4) (neg2 b88)
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b89 : ¬ v 89 := u4x0 h.g14.c2973 b26 b63 b28
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d9205 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 7 ∨ v 71 ∨ v 28 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : ¬ v 75 := u4x1 h.g39.c7175 b26 b81 (neg2 b89)
  have b33 : v 33 := u4x1 h.g39.c7184 b26 b81 (neg2 b89)
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b78 : ¬ v 78 := u5x0 h.g6.c714 b1 b55 b62 b7
  exact u4x4 h.g38.c7085 b5 b71 b78 (neg2 b89)

theorem d9207 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 63 ∨ v 7 ∨ v 20 ∨ ¬ v 73 ∨ v 15 ∨ ¬ v 49 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b64 : v 64 := u4x3 h.g10.c1744 b15 b50 b20
  have b66 : ¬ v 66 := u4x3 h.g10.c1745 b15 b50 b20
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b45 : v 45 := u4x1 h.g34.c6231 (neg2 b63) (neg2 b73) b83
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  exact u4x4 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35) (neg2 b49)

theorem d9208 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ v 71 ∨ ¬ v 54 ∨ ¬ v 29 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b78 : v 78 := u4x2 h.g38.c7085 b5 b71 (neg2 b89)
  exact u5x5 h.g6.c732 (neg2 b78) b1 b5 b62 b7

theorem d9209 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 7 ∨ v 20 ∨ ¬ v 21 ∨ ¬ v 73 ∨ v 15 ∨ ¬ v 49 ∨ v 91 ∨ v 28 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b63 : v 63 := u16x0 (d9204 v h) (neg2 b27) (neg2 b88) b7 b20 (neg2 b21) (neg2 b73) b15 (neg2 b49) b91 b28 (neg2 b54) (neg2 b77) b34 b62 (neg2 b4)
  have b6 : ¬ v 6 := u4x2 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u12x12 (d9207 v h) b6 (neg2 b63) b7 b20 (neg2 b73) b15 (neg2 b49) b91 (neg2 b54) (neg2 b77) b34 b62

theorem d9210 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 48 ∨ v 90 ∨ v 7 ∨ v 20 ∨ v 15 ∨ ¬ v 49 ∨ v 91 ∨ ¬ v 77 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b64 : v 64 := u4x3 h.g10.c1744 b15 b50 b20
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b41 : v 41 := u5x3 h.g44.c7891 (neg2 b64) b6 b34 b91
  have b57 : ¬ v 57 := u5x0 h.g48.c8362 b7 (neg2 b77) b83 b90
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d9211 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 46 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 48 ∨ v 90 ∨ v 27 ∨ v 7 ∨ v 71 ∨ v 91 ∨ v 28 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : ¬ v 60 := u5x0 h.g48.c8443 b28 (neg2 b77) b83 b90
  have b57 : ¬ v 57 := u5x0 h.g48.c8362 b7 (neg2 b77) b83 b90
  have b67 : v 67 := u4x3 h.g23.c4105 b46 b47 b60
  have b84 : v 84 := u5x3 h.g45.c7966 (neg2 b67) b27 b34 b91
  have b41 : v 41 := u5x3 h.g45.c7972 (neg2 b67) b27 b34 b91
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b42 : ¬ v 42 := u6x2 (d8993 v h) (neg2 b41) (neg2 b48) b71 (neg2 b6) (neg2 b84)
  exact u4x4 h.g19.c3531 b36 (neg2 b55) b57 b42

theorem d9212 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 20 ∨ ¬ v 21 ∨ v 15 ∨ v 28 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b26 : v 26 := u10x0 (d9205 v h) b7 b71 b28 (neg2 b54) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : v 5 := u9x0 (d9208 v h) b7 b71 (neg2 b54) (neg2 b29) b34 b62 (neg2 b4) (neg2 b88)
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b27 : ¬ v 27 := u17x0 (d9209 v h) (neg2 b5) (neg2 b26) b7 b20 (neg2 b21) (neg2 b73) b15 (neg2 b49) b91 b28 (neg2 b54) (neg2 b77) b34 b62 (neg2 b4) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b53 : ¬ v 53 := u5x2 h.g14.c2943 (neg2 b88) b25 b27 b28
  have b6 : v 6 := u11x0 (d9210 v h) (neg2 b48) b90 b7 b20 b15 (neg2 b49) b91 (neg2 b77) b34 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b83 : v 83 := u15x0 (d9211 v h) b46 b47 (neg2 b6) (neg2 b48) b90 b27 b7 b71 b91 b28 (neg2 b77) b34 b62 b36
  have b69 : v 69 := u5x4 h.g17.c3286 (neg2 b83) b34 (neg2 b54) b62
  have b55 : v 55 := u4x2 h.g14.c2799 (neg2 b83) b27 b28
  have b67 : ¬ v 67 := u5x0 h.g45.c7969 b27 b34 (neg2 b83) b91
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  exact u4x4 h.g23.c4090 b46 b53 (neg2 b63) b67

theorem d9213 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 18 ∨ v 20 ∨ ¬ v 73 ∨ v 28 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b53 : ¬ v 53 := u5x2 h.g13.c2644 (neg2 b77) b28 b27 b68
  have b67 : v 67 := u4x3 h.g10.c1798 b18 b53 b20
  have b66 : ¬ v 66 := u4x3 h.g10.c1799 b18 b53 b20
  have b84 : v 84 := u5x3 h.g45.c7966 (neg2 b67) b27 b34 b91
  have b83 : ¬ v 83 := u5x3 h.g45.c7969 (neg2 b67) b27 b34 b91
  have b41 : v 41 := u5x3 h.g45.c7972 (neg2 b67) b27 b34 b91
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  have b55 : v 55 := u5x2 h.g14.c2819 (neg2 b84) b28 b62 (neg2 b67)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  have b63 : v 63 := u5x3 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b42
  exact u4x4 h.g34.c6231 (neg2 b63) b45 (neg2 b73) b83

theorem d9214 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 6 ∨ ¬ v 7 ∨ v 20 ∨ ¬ v 21 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u4x1 h.g11.c1951 (neg2 b75) b20 b68
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b21)

theorem d9215 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 7 ∨ v 20 ∨ ¬ v 21 ∨ v 15 ∨ v 91 ∨ v 28 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : ¬ v 75 := u6x0 (d9214 v h) b6 (neg2 b7) b20 (neg2 b21) b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b52 : ¬ v 52 := u5x0 h.g28.c4634 b15 b75 b36 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g14.c2820 b28 b55 b62
  have b66 : ¬ v 66 := u5x0 h.g44.c7939 b20 b34 b84 b91
  have b64 : ¬ v 64 := u5x0 h.g44.c7885 b6 b34 b84 b91
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b3 : v 3 := u4x0 h.g4.c475 b52 b6 b66
  have b50 : v 50 := u4x1 h.g10.c1744 b15 b20 b64
  have b1 : ¬ v 1 := u4x0 h.g0.c65 (neg2 b29) (neg2 b3) (neg2 b31)
  exact u5x5 h.g27.c4580 (neg2 b50) b1 b75 b36 (neg2 b85)

theorem d9216 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 21 ∨ v 15 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b7 : v 7 := u11x0 (d9212 v h) b20 (neg2 b21) b15 b28 (neg2 b54) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b18 : ¬ v 18 := u4x1 h.g0.c39 (neg2 b4) (neg2 b7) (neg2 b21)
  have b27 : v 27 := u13x0 (d9213 v h) b18 b20 (neg2 b73) b28 (neg2 b54) b68 (neg2 b77) b34 b62 b81 b36 (neg2 b85)
  have b6 : v 6 := u14x0 (d9215 v h) (neg2 b7) b20 (neg2 b21) b15 b91 b28 (neg2 b54) b68 (neg2 b29) b34 b62 b36 (neg2 b85)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b26 : v 26 := u4x1 h.g14.c2784 (neg2 b82) b62 b28
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b5 : ¬ v 5 := u4x0 h.g0.c61 (neg2 b26) (neg2 b6) (neg2 b27)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b32 : v 32 := u4x1 h.g36.c6650 (neg2 b54) b39 (neg2 b88)
  have b35 : v 35 := u5x1 h.g47.c8287 (neg2 b54) (neg2 b77) b42 b89
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d9217 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 15 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b20 : v 20 := u10x0 (d9216 v h) (neg2 b21) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : ¬ v 48 := u4x1 h.g2.c315 (neg2 b20) (neg2 b21) (neg2 b49)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b26 : v 26 := u4x1 h.g14.c2784 (neg2 b82) b62 b28
  have b42 : ¬ v 42 := u4x3 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b21)
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c250 (neg2 b26) (neg2 b20) (neg2 b27)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b69 : v 69 := u4x3 h.g11.c2134 (neg2 b82) b19 b62
  have b66 : ¬ v 66 := u4x3 h.g11.c2135 (neg2 b82) b19 b62
  have b32 : v 32 := u4x1 h.g36.c6833 (neg2 b61) b83 (neg2 b88)
  have b33 : v 33 := u4x2 h.g41.c7540 (neg2 b69) b40 b91
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b3 : ¬ v 3 := u4x0 h.g0.c75 (neg2 b31) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  exact u5x5 h.g5.c598 (neg2 b73) b3 b5 (neg2 b57) b68

theorem d9218 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 20 ∨ v 21 ∨ v 28 ∨ ¬ v 54 ∨ v 34 ∨ v 62 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b26 : v 26 := u4x1 h.g14.c2784 (neg2 b82) b62 b28
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20) (neg2 b27)

theorem d9219 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 20 ∨ v 21 ∨ v 15 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b19 : ¬ v 19 := u4x0 h.g2.c250 (neg2 b26) (neg2 b20) (neg2 b27)
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g11.c2028 b15 b19 b62 b21
  have b82 : ¬ v 82 := u4x0 h.g11.c2136 b19 b62 b21
  have b63 : v 63 := u5x3 h.g11.c2217 (neg2 b85) b15 b19 b21
  have b84 : ¬ v 84 := u4x0 h.g11.c2190 b21 b19 b62
  have b45 : v 45 := u5x1 h.g24.c4189 (neg2 b73) b47 (neg2 b63) b68
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b55 : ¬ v 55 := u6x2 (d8899 v h) b47 b68 b84 b36 (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c308 (neg2 b45) (neg2 b20) (neg2 b48)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b80 : v 80 := u4x2 h.g39.c7157 b19 b33 (neg2 b89)
  exact u5x5 h.g11.c2064 (neg2 b80) b17 b55 b62 b21

theorem d9220 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 71 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b61 : v 61 := u5x3 h.g13.c2647 (neg2 b77) b28 b26 b68
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b7 : v 7 := u10x1 (d9205 v h) b26 b71 b28 (neg2 b54) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7805 (neg2 b54) b34 b82
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b74 : v 74 := u4x1 h.g39.c7166 b26 b81 (neg2 b89)
  exact u9x9 (d9168 v h) b90 b35 (neg2 b74) (neg2 b7) (neg2 b61) (neg2 b77) b34 (neg2 b4) (neg2 b88)

theorem d9221 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 61 ∨ v 90 ∨ ¬ v 54 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b83 : ¬ v 83 := u5x0 h.g17.c3291 b34 (neg2 b54) (neg2 b61) b35
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d9222 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 82 ∨ v 27 ∨ ¬ v 26 ∨ v 71 ∨ v 28 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b5 : v 5 := u9x0 (d9208 v h) b7 b71 (neg2 b54) (neg2 b29) b34 b62 (neg2 b4) (neg2 b88)
  have b25 : ¬ v 25 := u4x1 h.g0.c58 (neg2 b4) (neg2 b5) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b56 : v 56 := u5x2 h.g14.c2934 (neg2 b88) b25 b27 b28
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b70 : v 70 := u5x4 h.g18.c3454 (neg2 b89) b33 (neg2 b54) b34
  have b69 : v 69 := u5x4 h.g17.c3286 (neg2 b83) b34 (neg2 b54) b62
  have b55 : v 55 := u4x2 h.g14.c2799 (neg2 b83) b27 b28
  have b63 : ¬ v 63 := u4x2 h.g23.c4019 b43 (neg2 b56) (neg2 b70)
  exact u5x5 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63 (neg2 b69)

theorem d9223 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 20 ∨ v 15 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u9x0 (d9217 v h) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u8x0 (d9218 v h) (neg2 b20) b21 b28 (neg2 b54) b34 b62 b81
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b26 : v 26 := u9x0 (d9220 v h) b71 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : ¬ v 27 := u12x1 (d9219 v h) (neg2 b26) (neg2 b48) (neg2 b20) b21 b15 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b61 : ¬ v 61 := u12x0 (d9222 v h) b82 b27 (neg2 b26) b71 b28 (neg2 b54) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b52 : ¬ v 52 := u4x2 h.g11.c1992 (neg2 b77) b21 b61
  have b47 : ¬ v 47 := u4x1 h.g2.c313 (neg2 b19) (neg2 b20) (neg2 b48)
  have b24 : v 24 := u4x0 h.g12.c2448 b52 b27 b28
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b24) (neg2 b19) (neg2 b26)
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  have b80 : ¬ v 80 := u5x0 h.g11.c2064 b17 b55 b62 b21
  have b22 : v 22 := u4x0 h.g12.c2394 b50 b27 b28
  have b87 : v 87 := u4x3 h.g46.c8119 b21 (neg2 b77) b80
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24)
  exact u5x5 h.g33.c5978 (neg2 b54) b31 b75 b82 (neg2 b87)

theorem d9224 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 15 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b26 : v 26 := u9x0 (d9220 v h) b71 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b21 : ¬ v 21 := u9x0 (d9217 v h) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b48 : v 48 := u8x0 (d9218 v h) (neg2 b20) b21 b28 (neg2 b54) b34 b62 b81
  have b27 : ¬ v 27 := u12x1 (d9219 v h) (neg2 b26) (neg2 b48) (neg2 b20) b21 b15 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b53 : ¬ v 53 := u5x2 h.g13.c2644 (neg2 b77) b28 b27 b68
  have b82 : v 82 := u10x0 (d9223 v h) (neg2 b20) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b47 : ¬ v 47 := u4x1 h.g2.c313 (neg2 b19) (neg2 b20) (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7089 b71 (neg2 b82) b47
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b18 : ¬ v 18 := u4x1 h.g0.c37 (neg2 b4) (neg2 b5) (neg2 b19)
  have b41 : v 41 := u4x1 h.g45.c8026 (neg2 b69) b34 b91
  have b60 : v 60 := u4x2 h.g10.c1794 b18 b53 b21
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  exact u5x5 h.g48.c8449 (neg2 b60) b28 (neg2 b77) b42 b90

theorem d9225 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 15 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b53 : ¬ v 53 := u5x2 h.g13.c2644 (neg2 b77) b28 b27 b68
  have b21 : ¬ v 21 := u9x0 (d9217 v h) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b20 : ¬ v 20 := u9x0 (d9224 v h) b15 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b18 : v 18 := u4x0 h.g10.c1800 b53 b20 b21
  have b50 : v 50 := u4x1 h.g10.c1746 b15 b20 b21
  have b56 : v 56 := u5x2 h.g11.c2205 (neg2 b85) b15 b20 b21
  have b19 : v 19 := u4x1 h.g10.c1764 b15 b20 b21
  have b5 : ¬ v 5 := u4x2 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b19)
  have b7 : v 7 := u9x1 (d9208 v h) b5 b71 (neg2 b54) (neg2 b29) b34 b62 (neg2 b4) (neg2 b88)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  have b1 : v 1 := u5x1 h.g27.c4580 (neg2 b50) b75 b36 (neg2 b85)
  have b43 : v 43 := u5x1 h.g28.c4742 (neg2 b56) b75 b36 (neg2 b85)
  exact u4x4 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7) (neg2 b49)

theorem d9226 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 50 ∨ ¬ v 28 ∨ ¬ v 73 ∨ ¬ v 48 ∨ v 68 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b3 : v 3 := u5x1 h.g5.c592 (neg2 b73) (neg2 b50) b6 b68
  have b24 : ¬ v 24 := u4x1 h.g0.c57 (neg2 b3) (neg2 b7) (neg2 b28)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  exact u4x4 h.g33.c5853 b24 (neg2 b73) b81 b45

theorem d9227 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 56 ∨ ¬ v 50 ∨ v 21 ∨ ¬ v 28 ∨ v 71 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b7 : v 7 := u9x1 (d9208 v h) b5 b71 (neg2 b54) (neg2 b29) b34 b62 (neg2 b4) (neg2 b88)
  have b49 : ¬ v 49 := u8x0 (d9226 v h) (neg2 b7) (neg2 b50) (neg2 b28) (neg2 b73) (neg2 b48) b68 b81
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b80 : v 80 := u4x2 h.g46.c8121 b21 (neg2 b77) b49
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  have b45 : v 45 := u5x1 h.g25.c4368 (neg2 b80) (neg2 b56) b62 b49
  have b31 : v 31 := u5x1 h.g34.c6178 (neg2 b61) (neg2 b73) (neg2 b80) b90
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  exact u4x4 h.g3.c412 (neg2 b31) (neg2 b45) (neg2 b33) (neg2 b47)

theorem d9228 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 24 ∨ ¬ v 56 ∨ v 21 ∨ ¬ v 28 ∨ ¬ v 73 ∨ v 90 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b80 : v 80 := u4x2 h.g46.c8121 b21 (neg2 b77) b49
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b31 : v 31 := u5x1 h.g34.c6178 (neg2 b61) (neg2 b73) (neg2 b80) b90
  exact u4x4 h.g2.c330 (neg2 b24) (neg2 b31) (neg2 b28) (neg2 b35)

theorem d9229 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 15 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b28 : v 28 := u9x0 (d9225 v h) b15 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g10.c1746 b15 b20 b21
  have b56 : v 56 := u5x2 h.g11.c2205 (neg2 b85) b15 b20 b21
  have b19 : v 19 := u4x1 h.g10.c1764 b15 b20 b21
  have b5 : v 5 := u17x0 (d9227 v h) (neg2 b56) (neg2 b50) b21 (neg2 b28) b71 (neg2 b73) b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88)
  have b18 : ¬ v 18 := u4x1 h.g0.c37 (neg2 b4) (neg2 b5) (neg2 b19)
  have b53 : v 53 := u4x1 h.g10.c1800 b18 b20 b21
  have b76 : ¬ v 76 := u4x0 h.g13.c2617 b27 (neg2 b53) b68
  have b24 : v 24 := u5x1 h.g12.c2536 (neg2 b73) (neg2 b53) b27 b68
  have b59 : ¬ v 59 := u5x0 h.g29.c4823 b15 b76 b36 (neg2 b85)
  have b49 : v 49 := u10x0 (d9228 v h) (neg2 b24) (neg2 b56) b21 (neg2 b28) (neg2 b73) b90 (neg2 b54) (neg2 b77) b34
  have b7 : ¬ v 7 := u8x1 (d9226 v h) (neg2 b49) (neg2 b50) (neg2 b28) (neg2 b73) (neg2 b48) b68 b81
  have b45 : ¬ v 45 := u4x1 h.g3.c372 (neg2 b24) (neg2 b28) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b3 : v 3 := u4x0 h.g4.c480 (neg2 b50) b59 b7
  have b66 : v 66 := u4x3 h.g23.c4069 b45 (neg2 b56) b59
  have b17 : ¬ v 17 := u4x1 h.g0.c34 (neg2 b3) (neg2 b5) (neg2 b19)
  exact u5x5 h.g34.c6312 (neg2 b66) b17 (neg2 b73) b84 b45

theorem d9230 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 56 ∨ ¬ v 49 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 28 ∨ ¬ v 73 ∨ v 90 ∨ ¬ v 54 ∨ v 68 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x0 h.g2.c246 (neg2 b24) (neg2 b21) (neg2 b28)
  have b45 : ¬ v 45 := u4x1 h.g3.c372 (neg2 b24) (neg2 b28) (neg2 b49)
  have b19 : v 19 := u5x2 h.g10.c1897 (neg2 b73) b17 b20 b68
  have b61 : v 61 := u5x3 h.g24.c4177 (neg2 b73) b45 (neg2 b56) b68
  have b82 : v 82 := u4x3 h.g33.c6042 (neg2 b56) b45 (neg2 b73)
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  exact u4x4 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b21) (neg2 b35)

theorem d9231 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 49 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 28 ∨ ¬ v 73 ∨ v 27 ∨ v 68 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : v 45 := u4x3 h.g33.c5853 b24 (neg2 b73) b81
  have b26 : v 26 := u5x2 h.g13.c2545 (neg2 b73) b24 b27 b68
  have b17 : ¬ v 17 := u4x0 h.g2.c309 (neg2 b45) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c251 (neg2 b26) (neg2 b21) (neg2 b28)
  exact u5x5 h.g10.c1897 (neg2 b73) b17 b19 b20 b68

theorem d9232 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 28 ∨ v 15 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ v 34 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b24 : v 24 := u9x0 (d9231 v h) (neg2 b49) (neg2 b21) b20 (neg2 b28) (neg2 b73) b27 b68 b81
  have b17 : ¬ v 17 := u4x0 h.g2.c246 (neg2 b24) (neg2 b21) (neg2 b28)
  have b45 : ¬ v 45 := u4x1 h.g3.c372 (neg2 b24) (neg2 b28) (neg2 b49)
  have b56 : ¬ v 56 := u11x1 (d9230 v h) (neg2 b24) (neg2 b49) (neg2 b21) b20 (neg2 b28) (neg2 b73) b90 (neg2 b54) b68 b34
  have b19 : v 19 := u5x2 h.g10.c1897 (neg2 b73) b17 b20 b68
  have b66 : ¬ v 66 := u5x4 h.g11.c2204 (neg2 b85) b15 b56 b20
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b26 : ¬ v 26 := u4x1 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b28)
  have b59 : v 59 := u4x2 h.g23.c4078 b45 b47 b66
  have b76 : ¬ v 76 := u4x0 h.g13.c2626 b27 b26 b68
  exact u5x5 h.g29.c4823 (neg2 b59) b15 b76 b36 (neg2 b85)

theorem d9233 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 28 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ v 34 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u4x0 h.g2.c246 (neg2 b24) (neg2 b21) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b29) (neg2 b24) (neg2 b31)
  have b35 : ¬ v 35 := u4x3 h.g2.c330 (neg2 b24) (neg2 b31) (neg2 b28)
  have b19 : v 19 := u5x2 h.g10.c1897 (neg2 b73) b17 b20 b68
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b26 : ¬ v 26 := u4x1 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b28)
  have b25 : v 25 := u5x1 h.g13.c2572 (neg2 b74) b26 b27 b68
  exact u4x4 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b25) (neg2 b32)

theorem d9234 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 28 ∨ v 15 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ v 34 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b31 : v 31 := u4x0 h.g15.c3103 (neg2 b54) b34 b66
  have b24 : ¬ v 24 := u13x0 (d9233 v h) (neg2 b31) (neg2 b21) b20 (neg2 b28) (neg2 b73) b27 (neg2 b54) b68 (neg2 b29) b34 b81 (neg2 b85)
  have b26 : v 26 := u5x2 h.g13.c2545 (neg2 b73) b24 b27 b68
  have b52 : v 52 := u4x1 h.g12.c2446 b24 b27 b66
  have b19 : ¬ v 19 := u4x0 h.g2.c251 (neg2 b26) (neg2 b21) (neg2 b28)
  have b75 : v 75 := u5x2 h.g28.c4634 (neg2 b52) b15 b36 (neg2 b85)
  exact u5x5 h.g10.c1942 (neg2 b75) b19 (neg2 b52) b20 b68

theorem d9235 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 15 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b28 : v 28 := u9x0 (d9225 v h) b15 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b21 : v 21 := u10x0 (d9229 v h) b20 b15 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b49 : ¬ v 49 := u12x0 (d9232 v h) (neg2 b21) b20 (neg2 b28) b15 b27 (neg2 b54) b68 b34 b81 b36 (neg2 b85)
  have b66 : v 66 := u13x0 (d9234 v h) (neg2 b21) b20 (neg2 b28) b15 b27 (neg2 b54) b68 (neg2 b29) b34 b81 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g11.c2204 (neg2 b85) b15 b20 (neg2 b66)
  have b19 : v 19 := u4x1 h.g10.c1763 b15 b20 (neg2 b66)
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  exact u4x4 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b21) (neg2 b35)

theorem d9236 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 28 ∨ v 27 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b49 : ¬ v 49 := u4x3 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b21)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b26 : ¬ v 26 := u4x1 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b28)
  have b47 : ¬ v 47 := u4x1 h.g2.c313 (neg2 b19) (neg2 b20) (neg2 b48)
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b33 : v 33 := u4x1 h.g39.c7185 b26 b81 b47
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  exact u4x4 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b21) (neg2 b35)

theorem d9237 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 74 ∨ v 22 ∨ ¬ v 35 ∨ ¬ v 28 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b67 : ¬ v 67 := u4x3 h.g12.c2411 b22 b26 b27
  have b25 : v 25 := u5x1 h.g13.c2572 (neg2 b74) b26 b27 b68
  have b32 : v 32 := u4x0 h.g16.c3130 (neg2 b54) b34 b67
  exact u4x4 h.g3.c333 (neg2 b25) (neg2 b32) (neg2 b28) (neg2 b35)

theorem d9238 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 26 ∨ ¬ v 35 ∨ v 49 ∨ ¬ v 28 ∨ v 71 ∨ v 90 ∨ ¬ v 54 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x1 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b35)
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b40 : v 40 := u4x2 h.g40.c7324 (neg2 b61) b33 b90
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b42 : ¬ v 42 := u4x3 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d9239 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 28 ∨ ¬ v 73 ∨ ¬ v 48 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : ¬ v 24 := u4x1 h.g2.c246 (neg2 b17) (neg2 b21) (neg2 b28)
  have b45 : ¬ v 45 := u4x1 h.g2.c308 (neg2 b17) (neg2 b20) (neg2 b48)
  exact u4x4 h.g33.c5853 b24 (neg2 b73) b81 b45

theorem d9240 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 28 ∨ v 71 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b49 : ¬ v 49 := u4x3 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b21)
  have b19 : ¬ v 19 := u9x0 (d9236 v h) (neg2 b21) (neg2 b20) (neg2 b28) b27 (neg2 b54) (neg2 b77) b34 b81
  have b17 : ¬ v 17 := u7x0 (d9239 v h) (neg2 b21) (neg2 b20) (neg2 b28) (neg2 b73) (neg2 b48) b81
  have b61 : v 61 := u5x3 h.g10.c1891 (neg2 b73) b17 b19 b68
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b26 : ¬ v 26 := u10x1 (d9238 v h) (neg2 b61) (neg2 b35) b49 (neg2 b28) b71 b90 (neg2 b54) (neg2 b4) (neg2 b88)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b74 : ¬ v 74 := u9x1 (d9237 v h) b26 b22 (neg2 b35) (neg2 b28) b27 (neg2 b54) b68 b34
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9241 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 28 ∨ v 71 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b26 : v 26 := u9x0 (d9237 v h) (neg2 b74) b22 (neg2 b35) (neg2 b28) b27 (neg2 b54) b68 b34
  have b33 : ¬ v 33 := u4x1 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b35)
  have b49 : v 49 := u10x3 (d9238 v h) (neg2 b61) (neg2 b26) (neg2 b35) (neg2 b28) b71 b90 (neg2 b54) (neg2 b4) (neg2 b88)
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b40 : v 40 := u4x2 h.g40.c7324 (neg2 b61) b33 b90
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g3.c377 (neg2 b26) (neg2 b28) (neg2 b49)
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b42 : ¬ v 42 := u4x3 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28)
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  exact u4x4 h.g23.c4025 b43 b47 b57 (neg2 b70)

theorem d9242 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x1 h.g27.c4535 b15 b36 (neg2 b85)
  have b28 : v 28 := u9x0 (d9225 v h) b15 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b20 : v 20 := u9x0 (d9235 v h) b15 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b21 : ¬ v 21 := u15x0 (d9240 v h) (neg2 b20) (neg2 b28) b71 (neg2 b73) b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u13x0 (d9241 v h) (neg2 b28) b71 b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b47 : ¬ v 47 := u4x1 h.g2.c313 (neg2 b19) (neg2 b20) (neg2 b48)
  have b49 : v 49 := u4x1 h.g25.c4296 (neg2 b77) b47 b61
  have b45 : v 45 := u5x1 h.g24.c4186 (neg2 b73) b47 b61 b68
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b24 : ¬ v 24 := u4x0 h.g3.c372 (neg2 b45) (neg2 b28) (neg2 b49)
  have b17 : ¬ v 17 := u4x0 h.g2.c308 (neg2 b45) (neg2 b20) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b87 : ¬ v 87 := u4x3 h.g33.c5852 b24 (neg2 b73) b81
  have b80 : ¬ v 80 := u5x0 h.g11.c2064 b17 b55 b62 b21
  exact u4x4 h.g46.c8119 b21 (neg2 b77) b80 b87

theorem d9243 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 47 ∨ ¬ v 49 ∨ v 61 ∨ ¬ v 15 ∨ ¬ v 48 ∨ v 27 ∨ v 68 ∨ ¬ v 77 ∨ v 62 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g2.c299 (neg2 b15) (neg2 b20) (neg2 b48)
  have b21 : ¬ v 21 := u4x2 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b49)
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b84 : ¬ v 84 := u4x0 h.g11.c2172 b21 b55 b62
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19)
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : v 22 := u5x1 h.g14.c2851 (neg2 b85) b56 b27 b70
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d9244 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 55 ∨ v 75 ∨ v 47 ∨ ¬ v 15 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ v 81 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : v 19 := u5x2 h.g11.c2005 (neg2 b77) b21 b20 b68
  have b84 : ¬ v 84 := u4x0 h.g11.c2172 b21 b55 b62
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19)
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b32 : v 32 := u5x1 h.g18.c3427 (neg2 b88) (neg2 b54) b34 b70
  have b89 : ¬ v 89 := u5x0 h.g18.c3454 b33 (neg2 b54) b34 b70
  have b22 : ¬ v 22 := u4x1 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b53 : ¬ v 53 := u5x0 h.g28.c4660 b22 b75 b36 b89
  exact u4x4 h.g10.c1800 b18 b53 b20 b21

theorem d9245 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ v 61 ∨ ¬ v 28 ∨ ¬ v 15 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b20 : ¬ v 20 := u13x0 (d9243 v h) b47 (neg2 b49) b61 (neg2 b15) (neg2 b48) b27 b68 (neg2 b77) b62 b81 b36 (neg2 b85)
  have b21 : v 21 := u15x0 (d9244 v h) b20 b55 b75 b47 (neg2 b15) (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 b62 b81 b36 (neg2 b88)
  have b22 : ¬ v 22 := u4x1 h.g2.c237 (neg2 b15) (neg2 b21) (neg2 b28)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b53 : ¬ v 53 := u5x0 h.g28.c4661 b22 b75 b36 (neg2 b85)
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b67 : ¬ v 67 := u5x4 h.g14.c2852 (neg2 b85) b22 b56 b27
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  exact u4x4 h.g10.c1798 b18 b53 b20 b67

theorem d9246 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 76 ∨ v 75 ∨ v 26 ∨ ¬ v 49 ∨ ¬ v 28 ∨ ¬ v 15 ∨ v 27 ∨ ¬ v 54 ∨ ¬ v 29 ∨ v 34 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g2.c237 (neg2 b15) (neg2 b21) (neg2 b28)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b64 : v 64 := u4x3 h.g12.c2410 b22 b26 b27
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b1 : v 1 := u5x1 h.g7.c902 (neg2 b85) b56 b63 (neg2 b64)
  exact u4x4 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4) (neg2 b32)

theorem d9247 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 61 ∨ ¬ v 28 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : v 15 := u8x0 (d9242 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b47 : v 47 := u14x0 (d9245 v h) (neg2 b49) b61 (neg2 b28) (neg2 b15) b27 (neg2 b54) b68 (neg2 b77) b34 b62 b36 (neg2 b88) (neg2 b85)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g13.c2599 b26 b27 b68
  have b76 : ¬ v 76 := u4x0 h.g13.c2626 b27 b26 b68
  have b21 : ¬ v 21 := u14x0 (d9246 v h) b76 b75 b26 (neg2 b49) (neg2 b28) (neg2 b15) b27 (neg2 b54) (neg2 b29) b34 (neg2 b4) b36 (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19)
  have b43 : ¬ v 43 := u4x1 h.g2.c298 (neg2 b15) (neg2 b19) (neg2 b47)
  have b89 : ¬ v 89 := u4x3 h.g39.c7184 b26 b33 b81
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b69 : ¬ v 69 := u5x4 h.g21.c3818 (neg2 b85) b36 b56 b63
  exact u4x4 h.g14.c2782 (neg2 b82) b26 b62 b69

theorem d9248 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 21 ∨ ¬ v 47 ∨ v 49 ∨ ¬ v 48 ∨ v 68 ∨ ¬ v 77 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x2 h.g46.c8121 b21 (neg2 b77) b49
  have b17 : v 17 := u5x1 h.g11.c2064 (neg2 b80) b55 b62 b21
  have b45 : v 45 := u5x1 h.g25.c4359 (neg2 b80) b55 b62 b49
  have b20 : ¬ v 20 := u4x2 h.g2.c308 (neg2 b17) (neg2 b45) (neg2 b48)
  have b19 : ¬ v 19 := u4x2 h.g2.c307 (neg2 b17) (neg2 b45) (neg2 b47)
  exact u5x5 h.g11.c2005 (neg2 b77) b21 b19 b20 b68

theorem d9249 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 47 ∨ v 49 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b42 : v 42 := u4x2 h.g46.c8127 b21 (neg2 b77) b49
  have b55 : v 55 := u8x0 (d9248 v h) b21 (neg2 b47) b49 (neg2 b48) b68 (neg2 b77) b62
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b61 : ¬ v 61 := u13x0 (d9241 v h) (neg2 b28) b71 b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b26 : v 26 := u4x1 h.g13.c2599 (neg2 b75) b27 b68
  have b40 : v 40 := u4x1 h.g21.c3754 (neg2 b75) b61 b68
  exact u4x4 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28) (neg2 b42)

theorem d9250 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 49 ∨ v 90 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b83 : ¬ v 83 := u5x0 h.g17.c3288 b34 (neg2 b54) b62 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b56 : ¬ v 56 := u4x2 h.g25.c4287 (neg2 b77) b49 b61
  have b69 : v 69 := u6x2 (d9051 v h) (neg2 b82) b35 (neg2 b32) b62 (neg2 b4)
  exact u5x5 h.g21.c3818 (neg2 b85) b36 b56 b63 (neg2 b69)

theorem d9251 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u8x0 (d9242 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b35 : v 35 := u10x0 (d9250 v h) b49 b90 (neg2 b54) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b21 : ¬ v 21 := u4x2 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b47 : ¬ v 47 := u10x1 (d9249 v h) b21 b49 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x1 h.g27.c4556 b22 b81 (neg2 b85)
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  exact u13x13 (d9241 v h) (neg2 b61) (neg2 b28) b71 b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)

theorem d9252 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 61 ∨ v 27 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b71 : v 71 := u13x2 (d9241 v h) (neg2 b61) (neg2 b28) b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  exact u4x4 h.g27.c4556 b22 (neg2 b71) b81 (neg2 b85)

theorem d9253 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 91 ∨ v 43 ∨ v 90 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u5x0 h.g31.c5128 b43 (neg2 b71) b36 b91
  have b56 : ¬ v 56 := u5x0 h.g28.c4751 b43 (neg2 b71) b36 (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4939 b43 (neg2 b71) b36 b90
  exact u5x5 h.g21.c3817 (neg2 b85) b36 b56 b63 b70

theorem d9254 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 21 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u8x0 (d9251 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b15 : v 15 := u8x0 (d9242 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b28 : ¬ v 28 := u12x0 (d9252 v h) (neg2 b61) b27 (neg2 b54) b68 (neg2 b29) (neg2 b77) b34 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b26 : v 26 := u5x2 h.g13.c2653 (neg2 b77) b28 b27 b68
  have b71 : ¬ v 71 := u6x0 (d9253 v h) b91 b43 b90 b36 (neg2 b85)
  have b82 : v 82 := u12x1 (d9222 v h) (neg2 b61) b27 (neg2 b26) b71 b28 (neg2 b54) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  exact u4x4 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19) (neg2 b33)

theorem d9255 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u8x0 (d9251 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b15 : v 15 := u8x0 (d9242 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b61 : ¬ v 61 := u9x0 (d9254 v h) b21 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : ¬ v 28 := u10x2 (d9247 v h) (neg2 b49) b61 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b26 : v 26 := u5x2 h.g13.c2653 (neg2 b77) b28 b27 b68
  have b22 : ¬ v 22 := u4x1 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b50 : v 50 := u4x1 h.g12.c2394 b22 b27 b28
  have b56 : v 56 := u5x2 h.g14.c2853 (neg2 b85) b22 b27 b28
  have b7 : v 7 := u4x1 h.g6.c696 (neg2 b77) (neg2 b50) b61
  have b46 : v 46 := u5x1 h.g24.c4204 (neg2 b74) (neg2 b56) b61 b68
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d9256 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b15 : v 15 := u8x0 (d9242 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u8x0 (d9251 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b21 : v 21 := u8x0 (d9255 v h) b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3321 b35 (neg2 b54) b34
  have b83 : ¬ v 83 := u5x0 h.g17.c3288 b34 (neg2 b54) b62 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3510 b35 (neg2 b54) b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b67 : ¬ v 67 := u5x0 h.g45.c7966 b27 b34 b84 b91
  have b28 : ¬ v 28 := u10x2 (d9247 v h) (neg2 b49) b61 b27 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b53 : v 53 := u4x1 h.g10.c1798 b18 b20 b67
  exact u5x5 h.g13.c2644 (neg2 b77) b28 (neg2 b53) b27 b68

theorem d9257 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 18 ∨ v 1 ∨ v 84 ∨ v 43 ∨ ¬ v 21 ∨ ¬ v 26 ∨ v 61 ∨ ¬ v 49 ∨ v 28 ∨ ¬ v 27 ∨ v 68 ∨ ¬ v 29 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g12.c2284 (neg2 b88) b18 b56 b20
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b22 : v 22 := u5x1 h.g14.c2847 (neg2 b85) b56 b63 b28
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9258 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 61 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b26 : v 26 := u5x2 h.g13.c2647 (neg2 b77) b28 b61 b68
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b15 : v 15 := u9x1 (d9217 v h) (neg2 b21) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3321 b35 (neg2 b54) b34
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b48 : ¬ v 48 := u16x0 (d9257 v h) b18 b1 b84 b43 (neg2 b21) (neg2 b26) b61 (neg2 b49) b28 (neg2 b27) b68 (neg2 b29) b36 (neg2 b88) (neg2 b85)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b74 : ¬ v 74 := u5x0 h.g10.c1918 b18 b19 b61 b68
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9259 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 84 ∨ v 25 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  exact u5x5 h.g37.c6995 (neg2 b67) b25 b32 b84 (neg2 b88)

theorem d9260 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b26 : v 26 := u5x2 h.g13.c2647 (neg2 b77) b28 b61 b68
  have b53 : ¬ v 53 := u5x2 h.g13.c2638 (neg2 b77) b28 b61 b68
  have b21 : ¬ v 21 := u9x0 (d9258 v h) b61 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b19 : v 19 := u5x2 h.g11.c1999 (neg2 b77) b21 b61 b68
  have b20 : ¬ v 20 := u4x2 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b18 : v 18 := u4x0 h.g10.c1800 b53 b20 b21
  have b25 : ¬ v 25 := u4x1 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b5 : ¬ v 5 := u4x2 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b19)
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g14.c2820 b28 b55 b62
  have b32 : v 32 := u6x0 (d9259 v h) b84 b25 (neg2 b54) b34 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b29) (neg2 b18) (neg2 b32)
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d9264 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 61 ∨ v 28 ∨ ¬ v 27 ∨ ¬ v 54 ∨ v 34 ∨ v 62 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b26 : v 26 := u4x1 h.g14.c2784 (neg2 b82) b62 b28
  have b47 : v 47 := u4x1 h.g26.c4430 (neg2 b82) b62 (neg2 b70)
  have b48 : v 48 := u4x3 h.g43.c7809 (neg2 b54) b34 (neg2 b83)
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d9265 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 47 ∨ ¬ v 32 ∨ ¬ v 61 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x1 h.g40.c7323 (neg2 b61) (neg2 b82) b47
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  exact u4x4 h.g38.c7089 b5 b71 (neg2 b82) b47

theorem d9266 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 48 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : v 61 := u8x0 (d9260 v h) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u8x0 (d9264 v h) (neg2 b61) b28 (neg2 b27) (neg2 b54) b34 b62 (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b82 : ¬ v 82 := u8x0 (d9265 v h) b47 (neg2 b32) (neg2 b61) b62 (neg2 b4) b36 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g43.c7805 (neg2 b54) b34 b82
  have b35 : v 35 := u5x0 (d9221 v h) (neg2 b61) b90 (neg2 b54) b34
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b71 : ¬ v 71 := u6x0 (d9253 v h) b91 b43 b90 b36 (neg2 b85)
  have b5 : v 5 := u9x0 (d9208 v h) b7 b71 (neg2 b54) (neg2 b29) b34 b62 (neg2 b4) (neg2 b88)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b40 : v 40 := u4x2 h.g40.c7326 (neg2 b61) b33 b47
  have b69 : v 69 := u5x4 h.g17.c3286 (neg2 b83) b34 (neg2 b54) b62
  have b41 : v 41 := u5x1 h.g45.c8023 (neg2 b69) b34 (neg2 b83) b91
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d9267 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : v 61 := u8x0 (d9260 v h) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u8x0 (d9264 v h) (neg2 b61) b28 (neg2 b27) (neg2 b54) b34 b62 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2838 b28 b26 b62
  have b71 : v 71 := u9x1 (d9220 v h) b26 b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4960 b1 (neg2 b71) b84 b91
  exact u6x6 (d9146 v h) (neg2 b71) b82 b64 b1 b36 (neg2 b85)

theorem d9269 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 40 ∨ ¬ v 82 ∨ v 91 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u4x3 h.g17.c3268 (neg2 b82) b33 b62
  exact u4x4 h.g41.c7540 (neg2 b69) b40 b33 b91

theorem d9270 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b61 : v 61 := u8x0 (d9260 v h) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u8x0 (d9264 v h) (neg2 b61) b28 (neg2 b27) (neg2 b54) b34 b62 (neg2 b88)
  have b26 : v 26 := u8x0 (d9267 v h) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : ¬ v 48 := u9x1 (d9266 v h) (neg2 b26) b28 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b47 : v 47 := u8x1 (d9265 v h) (neg2 b82) (neg2 b32) (neg2 b61) b62 (neg2 b4) b36 (neg2 b85)
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  have b33 : v 33 := u5x0 (d9269 v h) b40 (neg2 b82) b91 b62
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d9271 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 48 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : v 28 := u7x0 (d9270 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b42 : ¬ v 42 := u4x3 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28)
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  have b61 : v 61 := u5x3 h.g21.c3808 (neg2 b77) b42 b40 b68
  have b63 : v 63 := u5x3 h.g21.c3837 (neg2 b85) b36 b40 b42
  have b32 : v 32 := u4x1 h.g36.c6833 (neg2 b61) b83 (neg2 b88)
  have b49 : v 49 := u4x1 h.g49.c8526 (neg2 b63) (neg2 b77) b83
  have b47 : v 47 := u8x1 (d9265 v h) (neg2 b82) (neg2 b32) (neg2 b61) b62 (neg2 b4) b36 (neg2 b85)
  exact u4x4 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28) (neg2 b49)

theorem d9272 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 1 ∨ ¬ v 32 ∨ v 48 ∨ ¬ v 54 ∨ v 68 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b56 : ¬ v 56 := u4x2 h.g25.c4264 (neg2 b76) b48 b68
  have b70 : v 70 := u5x4 h.g7.c904 (neg2 b85) b1 b56 (neg2 b57)
  have b7 : v 7 := u5x4 h.g7.c906 (neg2 b85) b1 b56 (neg2 b57)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  exact u4x4 h.g17.c3315 (neg2 b84) b35 (neg2 b54) b62

theorem d9273 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u7x0 (d9270 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b42 : ¬ v 42 := u4x3 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28)
  have b26 : ¬ v 26 := u8x0 (d9271 v h) b48 b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : v 69 := u4x3 h.g14.c2782 (neg2 b82) b26 b62
  have b67 : ¬ v 67 := u4x3 h.g14.c2783 (neg2 b82) b26 b62
  have b32 : v 32 := u4x0 h.g16.c3130 (neg2 b54) b34 b67
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b57 : ¬ v 57 := u11x0 (d9272 v h) b1 (neg2 b32) b48 (neg2 b54) b68 b34 b62 (neg2 b4) b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3521 b36 b57 (neg2 b69)
  have b55 : ¬ v 55 := u4x1 h.g19.c3530 b36 b57 (neg2 b69)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b89 : ¬ v 89 := u4x3 h.g39.c7175 b26 (neg2 b75) b81
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b7 : v 7 := u5x1 h.g47.c8179 (neg2 b50) (neg2 b77) b42 b89
  have b6 : v 6 := u5x3 h.g7.c916 (neg2 b85) b1 (neg2 b50) b70
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d9274 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 32 ∨ v 49 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x0 h.g46.c8073 (neg2 b77) b42 b49
  have b35 : v 35 := u5x1 h.g47.c8289 (neg2 b54) (neg2 b77) b42 b49
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d9275 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b28 : v 28 := u7x0 (d9270 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u7x0 (d9273 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b42 : v 42 := u6x0 (d9274 v h) (neg2 b32) b49 (neg2 b54) (neg2 b77) (neg2 b4)
  have b41 : ¬ v 41 := u4x1 h.g3.c357 (neg2 b27) (neg2 b28) (neg2 b42)
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b35 : v 35 := u10x0 (d9250 v h) b49 b90 (neg2 b54) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g36.c6668 b39 (neg2 b74) (neg2 b88)
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d9276 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b54 : v 54 := u7x0 (d9201 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u7x0 (d9256 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u7x0 (d9273 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9275 v h) b68 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b47 : v 47 := u4x1 h.g26.c4430 (neg2 b82) b62 (neg2 b70)
  have b26 : v 26 := u4x1 h.g14.c2783 (neg2 b82) b62 (neg2 b67)
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d9277 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 49 ∨ ¬ v 28 ∨ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x1 h.g16.c3131 b32 b34 (neg2 b68)
  have b48 : ¬ v 48 := u4x1 h.g3.c378 (neg2 b27) (neg2 b28) (neg2 b49)
  have b41 : v 41 := u4x2 h.g45.c8001 (neg2 b68) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b42 : ¬ v 42 := u4x3 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d9278 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b56 : v 56 := u5x2 h.g18.c3419 (neg2 b88) b32 b34 (neg2 b68)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b27 : ¬ v 27 := u8x0 (d9277 v h) (neg2 b49) (neg2 b28) b32 (neg2 b68) (neg2 b77) b34 (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b33 : v 33 := u4x1 h.g16.c3140 b32 b34 (neg2 b68)
  have b39 : v 39 := u4x2 h.g37.c7028 (neg2 b68) b32 (neg2 b88)
  have b54 : ¬ v 54 := u4x1 h.g16.c3131 b32 b34 (neg2 b68)
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b35 : v 35 := u4x1 h.g48.c8485 (neg2 b61) b42 b90
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  have b67 : ¬ v 67 := u5x4 h.g14.c2801 (neg2 b83) b27 (neg2 b53) b62
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b63 : ¬ v 63 := u4x2 h.g24.c4108 b46 b47 b67
  exact u5x5 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b63 b42

theorem d9279 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b39 : v 39 := u4x2 h.g37.c7028 (neg2 b68) b32 (neg2 b88)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b56 : v 56 := u5x2 h.g18.c3419 (neg2 b88) b32 b34 (neg2 b68)
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b27 : ¬ v 27 := u8x0 (d9277 v h) (neg2 b49) (neg2 b28) b32 (neg2 b68) (neg2 b77) b34 (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b42 : v 42 := u9x0 (d9278 v h) b32 (neg2 b68) (neg2 b77) b34 b62 b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  exact u4x4 h.g45.c8069 b7 (neg2 b77) (neg2 b84) (neg2 b91)

theorem d9280 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 41 ∨ ¬ v 42 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b32 : v 32 := u6x0 (d9279 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b78 : v 78 := u6x1 (d9145 v h) (neg2 b89) b5 b1 b36 (neg2 b85)
  have b7 : v 7 := u5x4 h.g6.c732 (neg2 b78) b1 b5 b62
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b40 : v 40 := u4x1 h.g22.c3950 (neg2 b89) b41 (neg2 b69)
  have b74 : ¬ v 74 := u4x2 h.g38.c7046 (neg2 b69) b39 (neg2 b88)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  exact u4x4 h.g39.c7166 b26 b74 b81 (neg2 b89)

theorem d9281 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 55 ∨ v 53 ∨ ¬ v 91 ∨ v 41 ∨ v 27 ∨ ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b69 : ¬ v 69 := u4x3 h.g20.c3608 b39 b53 b41
  have b67 : v 67 := u4x3 h.g20.c3607 b39 b53 b41
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b7 : v 7 := u4x0 h.g45.c8066 (neg2 b77) b78 (neg2 b91)
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b74 : ¬ v 74 := u5x2 h.g37.c6986 (neg2 b67) b25 b84 (neg2 b88)
  have b26 : v 26 := u5x2 h.g14.c2951 (neg2 b88) b25 b27 (neg2 b67)
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9282 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 42 ∨ v 27 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b32 : v 32 := u6x0 (d9279 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b89 : ¬ v 89 := u8x0 (d9280 v h) b41 (neg2 b42) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b53 : ¬ v 53 := u5x0 h.g43.c7783 b27 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3284 b34 b55 (neg2 b68)
  have b39 : v 39 := u15x0 (d9281 v h) b55 b53 (neg2 b91) b41 b27 (neg2 b32) (neg2 b29) (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b61 : ¬ v 61 := u5x0 h.g48.c8470 b35 (neg2 b77) b83 b90
  exact u4x4 h.g5.c687 (neg2 b77) b7 b54 b61

theorem d9283 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 42 ∨ v 90 ∨ ¬ v 32 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b54 : ¬ v 54 := u10x3 (d9250 v h) b35 b49 b90 (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  exact u4x4 h.g5.c693 (neg2 b77) b7 b54 b6

theorem d9284 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 39 ∨ v 49 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 29 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b5 : v 5 := u5x2 h.g6.c732 (neg2 b78) b1 b62 b7
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b74 : ¬ v 74 := u4x2 h.g36.c6668 (neg2 b55) b39 (neg2 b88)
  have b35 : v 35 := u5x1 h.g19.c3518 (neg2 b91) b33 b34 (neg2 b68)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9285 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 27 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b32 : v 32 := u6x0 (d9279 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : v 41 := u8x0 (d9282 v h) (neg2 b42) b27 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b39 : ¬ v 39 := u12x0 (d9283 v h) b49 (neg2 b41) (neg2 b42) b90 (neg2 b32) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b7 : v 7 := u13x0 (d9284 v h) b39 b49 (neg2 b32) (neg2 b68) (neg2 b29) (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u9x0 (d8984 v h) (neg2 b7) (neg2 b28) b27 b6 b25 b1 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u10x3 (d9250 v h) b35 b49 b90 (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g25.c4280 (neg2 b77) b49 b54 (neg2 b70)
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  have b33 : v 33 := u4x2 h.g17.c3302 (neg2 b83) b34 (neg2 b68)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u5x3 h.g47.c8345 (neg2 b56) b49 b35 (neg2 b91)
  have b69 : ¬ v 69 := u5x4 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d9286 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 42 ∨ ¬ v 77 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  exact u5x5 h.g21.c3819 (neg2 b85) b36 b56 b63 b42

theorem d9288 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 42 ∨ v 90 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  exact u5x5 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62 (neg2 b84)

theorem d9289 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 90 ∨ v 36 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u10x0 (d9288 v h) b42 b90 (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4) b36
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b55 : ¬ v 55 := u5x4 (d9045 v h) b42 b35 b90 (neg2 b77)
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b91 : ¬ v 91 := u5x0 h.g19.c3509 b35 (neg2 b54) b34 (neg2 b68)
  exact u4x4 h.g45.c7993 (neg2 b68) b34 b84 b91

theorem d9290 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : v 32 := u6x0 (d9279 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b42 : ¬ v 42 := u7x0 (d9285 v h) b27 b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  exact u9x9 (d9289 v h) b42 b90 b36 (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4)

theorem d9291 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : v 90 := u9x1 (d9289 v h) b42 b36 (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4)
  have b84 : v 84 := u4x2 h.g45.c7994 (neg2 b68) b34 (neg2 b90)
  have b33 : v 33 := u4x2 h.g18.c3491 (neg2 b90) b34 (neg2 b68)
  have b83 : ¬ v 83 := u4x2 h.g45.c7997 (neg2 b68) b34 (neg2 b90)
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  exact u5x5 h.g39.c7202 (neg2 b57) b5 (neg2 b75) b83 (neg2 b89)

theorem d9292 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 42 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u4x2 h.g45.c7994 (neg2 b68) b34 (neg2 b90)
  have b54 : ¬ v 54 := u4x2 h.g18.c3482 (neg2 b90) b34 (neg2 b68)
  have b33 : v 33 := u4x2 h.g18.c3491 (neg2 b90) b34 (neg2 b68)
  have b41 : v 41 := u4x2 h.g45.c8000 (neg2 b68) b34 (neg2 b90)
  have b56 : v 56 := u4x2 h.g18.c3473 (neg2 b90) b34 (neg2 b68)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b7 : v 7 := u4x1 h.g7.c894 (neg2 b84) b5 b62
  have b60 : ¬ v 60 := u4x3 h.g13.c2634 (neg2 b77) b28 b54
  have b53 : ¬ v 53 := u4x2 h.g14.c2829 (neg2 b84) b28 b62
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b70 : ¬ v 70 := u4x3 h.g23.c4088 b46 b53 b60
  exact u4x4 h.g8.c1060 (neg2 b90) b6 b5 b70

theorem d9293 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 75 ∨ ¬ v 84 ∨ v 90 ∨ ¬ v 42 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b7 : v 7 := u4x1 h.g7.c894 (neg2 b84) b5 b62
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b61 : ¬ v 61 := u5x0 h.g48.c8473 b35 (neg2 b77) (neg2 b84) b90
  have b54 : ¬ v 54 := u5x2 h.g17.c3314 (neg2 b84) b35 b62 (neg2 b68)
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b64 : ¬ v 64 := u5x4 h.g5.c632 (neg2 b75) b5 b54 b61
  have b41 : ¬ v 41 := u4x1 h.g3.c357 (neg2 b27) (neg2 b28) (neg2 b42)
  exact u4x4 h.g19.c3535 b36 (neg2 b55) b41 b64

theorem d9294 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 68 ∨ ¬ v 77 ∨ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : v 42 := u9x0 (d9291 v h) (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b90 : ¬ v 90 := u9x0 (d9292 v h) (neg2 b42) (neg2 b27) (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4)
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b5 : v 5 := u12x0 (d9293 v h) (neg2 b75) (neg2 b84) b90 (neg2 b42) (neg2 b27) (neg2 b32) (neg2 b68) (neg2 b77) b62 (neg2 b4) b36
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  have b89 : ¬ v 89 := u4x0 h.g18.c3464 b33 b34 (neg2 b68)
  have b83 : ¬ v 83 := u5x0 h.g17.c3296 b34 b33 b62 (neg2 b68)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  exact u4x4 h.g5.c687 (neg2 b77) b7 b54 b61

theorem d9295 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9126 v h) b62 (neg2 b85) (neg2 b4) b36 (neg2 b88)
  have b77 : v 77 := u6x0 (d9159 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d9160 v h) (neg2 b77) b81 b36 (neg2 b85)
  have b68 : v 68 := u6x0 (d9276 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d9279 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u6x0 (d9290 v h) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u9x0 (d9291 v h) (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b90 : ¬ v 90 := u9x0 (d9292 v h) (neg2 b42) (neg2 b27) (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4)
  have b84 : ¬ v 84 := u10x0 (d9294 v h) (neg2 b27) (neg2 b32) (neg2 b68) (neg2 b77) b34 b62 (neg2 b4) b36 (neg2 b85)
  have b48 : v 48 := u4x3 h.g45.c7995 (neg2 b68) b34 b84
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b41 : ¬ v 41 := u4x1 h.g3.c357 (neg2 b27) (neg2 b28) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28)
  have b89 : ¬ v 89 := u8x0 (d9280 v h) b41 (neg2 b42) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3284 b34 b55 (neg2 b68)
  have b35 : v 35 := u4x1 h.g48.c8479 (neg2 b61) b83 b90
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u13x13 (d9284 v h) b7 b39 b49 (neg2 b32) (neg2 b68) (neg2 b29) (neg2 b77) b34 b62 (neg2 b4) b81 (neg2 b88) (neg2 b85)

theorem d9296 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 7 ∨ v 49 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 91 ∨ ¬ v 48 ∨ v 1 ∨ ¬ v 77 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u5x4 h.g21.c3767 (neg2 b76) b41 b54 (neg2 b62)
  have b63 : ¬ v 63 := u4x3 h.g25.c4281 (neg2 b77) b49 b54
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b56 : v 56 := u5x2 h.g7.c903 (neg2 b85) b1 b63 b7
  have b5 : v 5 := u4x2 h.g8.c1083 (neg2 b91) b7 b63
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b60 : v 60 := u4x2 h.g23.c4098 b46 (neg2 b56) b49
  exact u4x4 h.g14.c2785 (neg2 b82) b26 (neg2 b60) b69

theorem d9297 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9298 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 5 ∨ v 54 ∨ ¬ v 56 ∨ v 35 ∨ ¬ v 28 ∨ ¬ v 91 ∨ ¬ v 48 ∨ v 1 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : ¬ v 41 := u4x1 h.g3.c357 (neg2 b27) (neg2 b28) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28)
  have b82 : v 82 := u5x3 h.g47.c8345 (neg2 b56) b49 b35 (neg2 b91)
  have b69 : ¬ v 69 := u5x4 h.g21.c3767 (neg2 b76) b41 b54 (neg2 b62)
  have b7 : v 7 := u13x1 (d9296 v h) b54 b49 b41 (neg2 b27) (neg2 b91) (neg2 b48) b1 (neg2 b77) (neg2 b76) (neg2 b62) (neg2 b4) (neg2 b85)
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d9299 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 67 ∨ v 27 ∨ ¬ v 28 ∨ ¬ v 48 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b40 : v 40 := u4x1 h.g20.c3622 b39 (neg2 b62) b67
  have b53 : v 53 := u4x1 h.g20.c3604 b39 (neg2 b62) b67
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b89 : ¬ v 89 := u4x3 h.g39.c7166 b26 b74 b81
  have b47 : v 47 := u4x3 h.g39.c7167 b26 b74 b81
  have b41 : v 41 := u5x3 h.g43.c7774 (neg2 b53) b27 (neg2 b76) b89
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9300 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 68 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b48 : v 48 := u4x3 h.g45.c7995 (neg2 b68) b34 b84
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b35 : ¬ v 35 := u9x0 (d9297 v h) (neg2 b28) (neg2 b32) (neg2 b42) (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b33 : v 33 := u5x2 h.g19.c3518 (neg2 b91) b35 b34 (neg2 b68)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b54 : ¬ v 54 := u5x2 h.g19.c3509 (neg2 b91) b35 b34 (neg2 b68)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b27 : ¬ v 27 := u15x0 (d9298 v h) b5 b54 (neg2 b56) b35 (neg2 b28) (neg2 b91) (neg2 b48) b1 (neg2 b77) (neg2 b42) (neg2 b76) (neg2 b62) (neg2 b4) (neg2 b85)
  have b67 : ¬ v 67 := u4x3 h.g13.c2609 (neg2 b76) b27 b54
  have b39 : v 39 := u10x0 (d9299 v h) b67 b27 (neg2 b28) (neg2 b48) (neg2 b42) (neg2 b76) (neg2 b62) b81 (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b63 : v 63 := u5x3 h.g7.c921 (neg2 b85) b1 b5 b7
  have b70 : v 70 := u5x4 h.g22.c3838 (neg2 b85) b36 b40 (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  exact u4x4 h.g23.c4100 b46 (neg2 b56) (neg2 b63) (neg2 b70)

theorem d9301 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 54 ∨ ¬ v 84 ∨ v 90 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u5x0 h.g48.c8473 b35 (neg2 b77) (neg2 b84) b90
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  exact u5x5 h.g5.c632 (neg2 b75) b5 b54 b61 (neg2 b64)

theorem d9302 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 84 ∨ ¬ v 68 ∨ v 90 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b35 : v 35 := u11x0 (d9301 v h) b54 (neg2 b84) b90 b34 (neg2 b32) (neg2 b77) (neg2 b62) (neg2 b4) b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b91 : ¬ v 91 := u4x3 h.g45.c8069 b7 (neg2 b77) (neg2 b84)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b41 : v 41 := u4x2 h.g45.c7999 (neg2 b68) b34 b91
  have b83 : ¬ v 83 := u4x2 h.g45.c7996 (neg2 b68) b34 b91
  have b48 : ¬ v 48 := u6x1 (d8993 v h) (neg2 b41) (neg2 b42) b71 (neg2 b6) (neg2 b84)
  have b33 : v 33 := u4x1 h.g40.c7318 (neg2 b61) b83 b90
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  exact u5x5 h.g22.c3838 (neg2 b85) b36 b40 (neg2 b62) b70

theorem d9303 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 90 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u10x0 (d9300 v h) (neg2 b68) b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u12x0 (d9302 v h) (neg2 b84) (neg2 b68) b90 b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b62) (neg2 b4) b36 (neg2 b85)
  have b35 : v 35 := u5x1 h.g17.c3320 (neg2 b84) (neg2 b54) b34 (neg2 b68)
  have b30 : v 30 := u4x0 h.g15.c3077 (neg2 b54) b34 (neg2 b68)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b37 : ¬ v 37 := u4x1 h.g3.c389 (neg2 b30) (neg2 b35) (neg2 b42)
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b44 : v 44 := u4x3 h.g31.c5148 b2 b71 b37
  exact u4x4 h.g3.c410 (neg2 b30) (neg2 b44) (neg2 b35) (neg2 b49)

theorem d9304 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 49 ∨ ¬ v 35 ∨ ¬ v 32 ∨ ¬ v 42 ∨ v 71 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b37 : ¬ v 37 := u4x1 h.g3.c389 (neg2 b30) (neg2 b35) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g3.c410 (neg2 b30) (neg2 b35) (neg2 b49)
  exact u4x4 h.g31.c5148 b2 b71 b37 b44

theorem d9305 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 82 ∨ ¬ v 49 ∨ ¬ v 35 ∨ ¬ v 32 ∨ v 71 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  exact u4x4 h.g38.c7089 b5 b71 (neg2 b82) b47

theorem d9306 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 54 ∨ v 68 ∨ v 90 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b28 : ¬ v 28 := u9x1 (d9297 v h) (neg2 b35) (neg2 b32) (neg2 b42) (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b30 : ¬ v 30 := u7x0 (d9304 v h) (neg2 b49) (neg2 b35) (neg2 b32) (neg2 b42) b71 (neg2 b4)
  have b37 : v 37 := u4x1 h.g32.c5569 (neg2 b62) b30 b90
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b82 : v 82 := u4x2 h.g32.c5349 (neg2 b54) b30 b44
  have b23 : v 23 := u4x0 h.g31.c5196 b74 b81 b44
  have b33 : ¬ v 33 := u7x0 (d9305 v h) (neg2 b82) (neg2 b49) (neg2 b35) (neg2 b32) b71 (neg2 b4)
  have b40 : v 40 := u5x1 h.g40.c7348 (neg2 b62) b33 (neg2 b82) b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b26 : ¬ v 26 := u4x2 h.g3.c345 (neg2 b23) (neg2 b37) (neg2 b40)
  exact u5x5 h.g13.c2647 (neg2 b77) b28 b26 b61 b68

theorem d9307 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 2 ∨ ¬ v 30 ∨ ¬ v 32 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : v 37 := u4x2 h.g31.c5148 b2 b71 b44
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b37) (neg2 b32)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b23 : v 23 := u4x0 h.g31.c5196 b74 b81 b44
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b29) (neg2 b23) (neg2 b30)

theorem d9308 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 39 ∨ ¬ v 32 ∨ ¬ v 29 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b11 : ¬ v 11 := u4x2 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  exact u4x4 h.g35.c6470 b11 b72 b39 (neg2 b88)

theorem d9309 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 90 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u10x0 (d9303 v h) b90 b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b35 : ¬ v 35 := u14x0 (d9306 v h) (neg2 b54) b68 b90 (neg2 b32) (neg2 b77) (neg2 b42) b71 (neg2 b29) (neg2 b62) (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b30 : v 30 := u4x0 h.g15.c3078 (neg2 b54) b34 b35
  have b3 : ¬ v 3 := u4x0 h.g0.c75 (neg2 b31) (neg2 b4) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b44 : v 44 := u10x0 (d9307 v h) b2 (neg2 b30) (neg2 b32) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b45 : ¬ v 45 := u4x3 h.g3.c406 (neg2 b30) (neg2 b44) (neg2 b31)
  have b38 : v 38 := u4x2 h.g33.c5796 b3 b71 b45
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32)
  have b72 : v 72 := u7x0 (d9308 v h) b39 (neg2 b32) (neg2 b29) b36 (neg2 b88) (neg2 b85)
  have b37 : ¬ v 37 := u4x1 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u4x4 h.g32.c5560 (neg2 b62) b37 (neg2 b72) b90

theorem d9310 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b68 : ¬ v 68 := u10x0 (d9303 v h) b90 b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u10x0 (d9309 v h) b90 b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : v 41 := u5x1 h.g21.c3766 (neg2 b76) b54 (neg2 b62) b68
  have b48 : v 48 := u4x1 h.g25.c4255 (neg2 b76) b54 b68
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  exact u4x4 h.g46.c8148 b28 (neg2 b77) b81 b49

theorem d9311 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 54 ∨ ¬ v 27 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 62 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u5x1 h.g21.c3766 (neg2 b76) b54 (neg2 b62) b68
  have b48 : v 48 := u4x1 h.g25.c4255 (neg2 b76) b54 b68
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u4x4 h.g46.c8148 b28 (neg2 b77) b81 b49

theorem d9312 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : v 90 := u9x0 (d9310 v h) b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7670 b34 b81 (neg2 b90)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b68 : v 68 := u8x0 (d9311 v h) b54 (neg2 b27) (neg2 b77) (neg2 b42) (neg2 b76) (neg2 b62) b81
  have b84 : v 84 := u10x0 (d9300 v h) (neg2 b68) b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b33 : v 33 := u4x2 h.g18.c3491 (neg2 b90) b34 (neg2 b68)
  have b41 : v 41 := u4x2 h.g45.c8000 (neg2 b68) b34 (neg2 b90)
  have b56 : v 56 := u4x2 h.g18.c3473 (neg2 b90) b34 (neg2 b68)
  have b49 : v 49 := u4x1 h.g47.c8340 (neg2 b56) (neg2 b77) (neg2 b84)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b82 : v 82 := u5x3 h.g44.c7859 (neg2 b56) b48 b34 (neg2 b90)
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b35 : ¬ v 35 := u7x3 (d9305 v h) (neg2 b33) (neg2 b82) (neg2 b49) (neg2 b32) b71 (neg2 b4)
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  exact u4x4 h.g17.c3312 (neg2 b84) b35 b55 b34

theorem d9313 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b90 : v 90 := u9x0 (d9310 v h) b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7670 b34 b81 (neg2 b90)
  have b54 : v 54 := u9x0 (d9312 v h) b34 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u4x3 h.g18.c3482 (neg2 b90) b34 (neg2 b54)
  have b82 : v 82 := u5x3 h.g43.c7796 (neg2 b54) b34 (neg2 b76) (neg2 b90)
  have b41 : v 41 := u5x3 h.g43.c7802 (neg2 b54) b34 (neg2 b76) (neg2 b90)
  have b35 : v 35 := u4x3 h.g18.c3483 (neg2 b90) b34 (neg2 b54)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b49 : v 49 := u4x3 h.g46.c8148 b28 (neg2 b77) b81
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b33 : ¬ v 33 := u7x0 (d9305 v h) (neg2 b82) (neg2 b49) (neg2 b35) (neg2 b32) b71 (neg2 b4)
  have b56 : ¬ v 56 := u4x2 h.g25.c4264 (neg2 b76) b48 b68
  have b69 : v 69 := u5x4 h.g17.c3265 (neg2 b82) b33 (neg2 b54) b34
  exact u5x5 h.g22.c3902 (neg2 b88) b39 b56 (neg2 b62) (neg2 b69)

theorem d9314 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 32 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u4x0 h.g43.c7661 (neg2 b76) b81 (neg2 b90)
  have b41 : v 41 := u4x2 h.g42.c7577 b6 b71 (neg2 b90)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  exact u4x4 h.g37.c6857 (neg2 b62) b39 (neg2 b74) (neg2 b88)

theorem d9315 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 90 ∨ ¬ v 34 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b72 : v 72 := u7x0 (d9308 v h) b39 (neg2 b32) (neg2 b29) b36 (neg2 b88) (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b37 : v 37 := u4x1 h.g32.c5560 (neg2 b62) (neg2 b72) b90
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b48 : v 48 := u4x3 h.g43.c7662 b27 (neg2 b76) b81
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g4.c430 (neg2 b37) (neg2 b41) (neg2 b48)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b23 : v 23 := u4x0 h.g32.c5214 b30 b81 b44
  exact u4x4 h.g3.c347 (neg2 b23) (neg2 b37) (neg2 b28) (neg2 b42)

theorem d9316 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 39 ∨ v 27 ∨ v 46 ∨ ¬ v 48 ∨ v 41 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b35 : ¬ v 35 := u9x0 (d9297 v h) (neg2 b28) (neg2 b32) (neg2 b42) (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b67 : v 67 := u10x1 (d9299 v h) b39 b27 (neg2 b28) (neg2 b48) (neg2 b42) (neg2 b76) (neg2 b62) b81 (neg2 b88)
  have b54 : v 54 := u4x2 h.g13.c2609 (neg2 b76) b27 (neg2 b67)
  have b53 : ¬ v 53 := u5x2 h.g14.c2942 (neg2 b88) b25 b27 (neg2 b67)
  have b91 : v 91 := u5x4 h.g45.c7963 (neg2 b67) b27 (neg2 b76) b41
  have b63 : ¬ v 63 := u4x2 h.g23.c4092 b46 b53 b49
  exact u4x4 h.g19.c3504 (neg2 b91) b35 (neg2 b54) b63

theorem d9317 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 27 ∨ v 46 ∨ ¬ v 48 ∨ v 41 ∨ v 90 ∨ ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b72 : v 72 := u7x0 (d9308 v h) b39 (neg2 b32) (neg2 b29) b36 (neg2 b88) (neg2 b85)
  have b37 : v 37 := u4x1 h.g32.c5560 (neg2 b62) (neg2 b72) b90
  have b49 : v 49 := u15x0 (d9316 v h) b39 b27 b46 (neg2 b48) b41 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b76) (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b23 : v 23 := u4x0 h.g31.c5196 b74 b81 b44
  have b28 : ¬ v 28 := u4x2 h.g3.c347 (neg2 b23) (neg2 b37) (neg2 b42)
  have b91 : ¬ v 91 := u4x3 h.g46.c8147 b28 (neg2 b77) b81
  have b53 : ¬ v 53 := u4x2 h.g13.c2646 (neg2 b77) b28 b27
  have b67 : ¬ v 67 := u5x0 h.g45.c7963 b27 (neg2 b76) b41 b91
  exact u4x4 h.g20.c3604 b39 b53 (neg2 b62) b67

theorem d9318 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 90 ∨ v 6 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 42 ∨ ¬ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b5 : v 5 := u5x2 h.g7.c927 (neg2 b85) b1 b6 b7
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d9319 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b34 : v 34 := u8x0 (d9313 v h) (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b90 : ¬ v 90 := u11x0 (d9314 v h) b6 (neg2 b34) (neg2 b32) (neg2 b76) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u10x0 (d9315 v h) b90 (neg2 b34) (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b62) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7578 b6 b71 b41
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u9x0 (d9318 v h) b90 b6 b1 (neg2 b32) (neg2 b42) (neg2 b62) (neg2 b4) (neg2 b85)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b27 : v 27 := u13x1 (d9317 v h) b39 b46 (neg2 b48) b41 b90 (neg2 b32) (neg2 b77) (neg2 b42) (neg2 b62) b36 (neg2 b88) (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27) (neg2 b34)

theorem d9320 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ ¬ v 34 ∨ v 90 ∨ v 7 ∨ ¬ v 39 ∨ ¬ v 77 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b5 : v 5 := u4x2 h.g6.c711 (neg2 b77) b7 b6
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b48 : v 48 := u4x3 h.g42.c7578 b6 b71 b41
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b91 : v 91 := u5x4 h.g44.c7882 (neg2 b64) b6 (neg2 b76) b41
  have b56 : v 56 := u5x2 h.g8.c1070 (neg2 b91) b7 b6 (neg2 b64)
  exact u5x5 h.g28.c4742 (neg2 b56) b43 b75 b36 (neg2 b85)

theorem d9323 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 57 ∨ ¬ v 63 ∨ v 43 ∨ ¬ v 48 ∨ v 22 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x3 h.g23.c4011 b43 b50 (neg2 b63)
  have b28 : v 28 := u4x3 h.g12.c2388 b22 b50 b57
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9324 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 48 ∨ v 22 ∨ ¬ v 27 ∨ ¬ v 34 ∨ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b53 : v 53 := u4x1 h.g16.c3120 b32 (neg2 b61) b35
  exact u4x4 h.g12.c2397 b22 (neg2 b53) b57 b28

theorem d9326 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 41 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g45.c8046 b48 (neg2 b76) b41
  have b56 : ¬ v 56 := u4x0 h.g44.c7857 b48 (neg2 b76) b41
  exact u5x5 h.g21.c3820 (neg2 b85) b36 b56 (neg2 b62) b70

theorem d9327 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 46 ∨ ¬ v 48 ∨ ¬ v 34 ∨ v 90 ∨ v 7 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9328 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 34 ∨ v 90 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b6 : v 6 := u11x0 (d9320 v h) b41 (neg2 b34) b90 b7 (neg2 b39) (neg2 b77) (neg2 b62) (neg2 b4) b36 (neg2 b85)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b70 : v 70 := u11x0 (d9327 v h) b46 (neg2 b48) (neg2 b34) b90 b7 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u5x3 h.g38.c7076 (neg2 b70) b46 b32 (neg2 b88)
  have b57 : ¬ v 57 := u5x0 h.g48.c8365 b7 (neg2 b77) (neg2 b84) b90
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  exact u5x5 h.g18.c3417 (neg2 b88) b32 b56 (neg2 b61) b35

theorem d9329 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 90 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9319 v h) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b41 : v 41 := u10x0 (d9328 v h) (neg2 b34) b90 b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b5 : v 5 := u4x2 h.g6.c711 (neg2 b77) b7 b6
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b63 : v 63 := u5x3 h.g18.c3423 (neg2 b88) b32 (neg2 b54) b35
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b47 : v 47 := u4x1 h.g26.c4432 (neg2 b82) (neg2 b63) b69
  have b70 : v 70 := u5x4 h.g22.c3838 (neg2 b85) b36 b40 (neg2 b62)
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  exact u4x4 h.g23.c4010 b43 b50 (neg2 b63) (neg2 b70)

theorem d9330 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b5 : v 5 := u4x2 h.g6.c711 (neg2 b77) b7 b6
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b68 : ¬ v 68 := u5x4 h.g18.c3428 (neg2 b88) b32 (neg2 b54) b34
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b75 : ¬ v 75 := u4x0 h.g21.c3757 b40 (neg2 b62) b68
  have b33 : v 33 := u4x1 h.g17.c3274 (neg2 b82) b34 b69
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c67 (neg2 b29) (neg2 b5) (neg2 b33)
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b78 : ¬ v 78 := u5x0 h.g6.c720 b1 b55 b6 b7
  have b91 : v 91 := u5x4 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b84
  exact u4x4 h.g45.c8066 b7 (neg2 b77) b78 (neg2 b91)

theorem d9331 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 46 ∨ v 41 ∨ v 34 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g22.c3838 (neg2 b85) b36 b40 (neg2 b62)
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b84 : v 84 := u5x3 h.g38.c7076 (neg2 b70) b46 b32 (neg2 b88)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  exact u4x4 h.g45.c8069 b7 (neg2 b77) (neg2 b84) (neg2 b91)

theorem d9332 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 61 ∨ ¬ v 40 ∨ v 41 ∨ v 34 ∨ v 90 ∨ v 32 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b33 : v 33 := u5x2 h.g17.c3298 (neg2 b83) b34 (neg2 b61) b69
  have b54 : ¬ v 54 := u4x2 h.g17.c3292 (neg2 b83) b34 b69
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  exact u4x4 h.g37.c7022 (neg2 b68) b32 b84 (neg2 b88)

theorem d9333 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9319 v h) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b34 : ¬ v 34 := u8x0 (d9329 v h) b90 (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : v 6 := u9x0 (d9330 v h) b34 b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u11x0 (d9331 v h) b46 b41 b34 b7 b32 (neg2 b77) (neg2 b62) b36 (neg2 b88) (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b69 : v 69 := u10x0 (d9332 v h) (neg2 b61) (neg2 b40) b41 b34 b90 b32 (neg2 b42) (neg2 b76) (neg2 b88)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b54 : v 54 := u4x2 h.g21.c3770 (neg2 b76) b41 (neg2 b69)
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  exact u4x4 h.g23.c4100 b46 (neg2 b56) (neg2 b63) (neg2 b70)

theorem d9334 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 90 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b6 : v 6 := u9x0 (d9330 v h) b34 b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g43.c7811 b34 b41 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d9335 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 48 ∨ v 41 ∨ v 22 ∨ ¬ v 34 ∨ ¬ v 27 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 76 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b49 : ¬ v 49 := u8x0 (d9324 v h) b57 (neg2 b61) (neg2 b48) b22 (neg2 b27) (neg2 b34) b32
  exact u4x4 h.g45.c8070 b7 (neg2 b77) (neg2 b84) b49

theorem d9336 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 54 ∨ v 43 ∨ ¬ v 48 ∨ v 55 ∨ v 69 ∨ v 22 ∨ ¬ v 27 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b61 : ¬ v 61 := u5x3 h.g18.c3425 (neg2 b88) b32 (neg2 b54) (neg2 b68)
  have b63 : v 63 := u5x3 h.g18.c3422 (neg2 b88) b32 (neg2 b54) (neg2 b68)
  have b57 : ¬ v 57 := u5x3 h.g7.c877 (neg2 b84) b7 b55 b69
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  exact u7x7 (d9323 v h) b50 b57 (neg2 b63) b43 (neg2 b48) b22 (neg2 b27)

theorem d9337 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 90 ∨ v 7 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b27 : v 27 := u4x0 h.g43.c7661 (neg2 b76) b81 (neg2 b90)
  have b34 : v 34 := u9x0 (d9334 v h) (neg2 b90) b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g45.c8018 b41 (neg2 b76) (neg2 b90)
  have b55 : ¬ v 55 := u4x0 h.g44.c7829 b41 (neg2 b76) (neg2 b90)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b54 : v 54 := u11x0 (d9335 v h) (neg2 b48) b41 b22 (neg2 b34) (neg2 b27) b7 b32 (neg2 b77) (neg2 b76) (neg2 b88)
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b68 : ¬ v 68 := u12x0 (d9336 v h) (neg2 b54) b43 (neg2 b48) b55 b69 b22 (neg2 b27) b7 b32 (neg2 b77) (neg2 b88)
  have b40 : v 40 := u5x2 h.g21.c3784 (neg2 b76) b41 (neg2 b62) b68
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b33 : v 33 := u4x1 h.g17.c3271 (neg2 b82) (neg2 b61) b69
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9338 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b32 : ¬ v 32 := u7x0 (d9319 v h) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b90 : v 90 := u7x0 (d9333 v h) (neg2 b77) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7661 (neg2 b76) b81 (neg2 b90)
  have b34 : v 34 := u9x0 (d9334 v h) (neg2 b90) b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b41 : v 41 := u9x0 (d9337 v h) (neg2 b90) b7 b32 (neg2 b77) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b60 : ¬ v 60 := u4x2 h.g12.c2391 b22 b50 b28
  exact u4x4 h.g16.c3126 b32 (neg2 b54) b60 b35

theorem d9339 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 22 ∨ ¬ v 27 ∨ ¬ v 39 ∨ v 32 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 76 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b50 : ¬ v 50 := u4x2 h.g5.c675 (neg2 b76) b6 b7
  have b60 : ¬ v 60 := u4x2 h.g12.c2391 b22 b50 b28
  exact u4x4 h.g16.c3126 b32 (neg2 b54) b60 b35

theorem d9340 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 39 ∨ v 32 ∨ v 7 ∨ ¬ v 34 ∨ v 77 ∨ ¬ v 42 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7661 (neg2 b76) b81 (neg2 b90)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b67 : ¬ v 67 := u5x0 h.g30.c5039 b22 b77 b36 (neg2 b85)
  have b41 : ¬ v 41 := u10x0 (d9339 v h) b22 (neg2 b27) (neg2 b39) b32 b7 (neg2 b34) (neg2 b42) (neg2 b76) (neg2 b4)
  have b6 : v 6 := u4x0 h.g42.c7586 (neg2 b76) b41 (neg2 b90)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b63 : v 63 := u5x3 h.g7.c910 (neg2 b85) b1 (neg2 b50) b70
  exact u4x4 h.g23.c4099 b46 (neg2 b56) (neg2 b63) b67

theorem d9341 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 90 ∨ v 32 ∨ v 7 ∨ ¬ v 34 ∨ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b46 : v 46 := u11x1 (d9327 v h) b70 (neg2 b48) (neg2 b34) b90 b7 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b6 : ¬ v 6 := u4x2 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b48)
  exact u4x4 h.g5.c657 (neg2 b75) b5 b6 b7

theorem d9342 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b90 : ¬ v 90 := u12x0 (d9340 v h) (neg2 b39) b32 b7 (neg2 b34) b77 (neg2 b42) (neg2 b62) (neg2 b4) b81 b36 (neg2 b85)
  have b48 : ¬ v 48 := u10x0 (d9341 v h) b90 b32 b7 (neg2 b34) b77 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b27 : v 27 := u4x0 h.g43.c7662 (neg2 b76) b81 b48
  have b41 : v 41 := u5x1 (d9326 v h) b48 (neg2 b62) b36 (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  exact u10x10 (d9339 v h) (neg2 b41) b22 (neg2 b27) (neg2 b39) b32 b7 (neg2 b34) (neg2 b42) (neg2 b76) (neg2 b4)

theorem d9343 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b32 : v 32 := u8x0 (d9342 v h) b7 (neg2 b34) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x2 h.g7.c918 (neg2 b85) b1 b6 b7
  exact u4x4 h.g19.c3523 b36 b50 (neg2 b62) b64

theorem d9344 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b7 : v 7 := u7x0 (d9343 v h) (neg2 b34) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : v 32 := u4x2 h.g37.c6866 (neg2 b62) b39 (neg2 b88)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b48 : v 48 := u4x3 h.g43.c7662 b27 (neg2 b76) b81
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u5x5 h.g31.c5120 (neg2 b70) b43 b77 b36 (neg2 b85)

theorem d9345 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 50 ∨ v 55 ∨ v 1 ∨ v 69 ∨ ¬ v 76 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u5x0 h.g6.c718 b1 b55 b6 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  exact u5x5 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b82 b89

theorem d9346 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : v 32 := u4x2 h.g37.c6866 (neg2 b62) b39 (neg2 b88)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b67 : ¬ v 67 := u5x0 h.g37.c6983 b25 b77 b39 (neg2 b88)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b6 : v 6 := u8x0 (d9345 v h) b5 (neg2 b50) b55 b1 b69 (neg2 b76) b71
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b27 : v 27 := u10x2 (d9299 v h) b39 b67 (neg2 b28) (neg2 b48) (neg2 b42) (neg2 b76) (neg2 b62) b81 (neg2 b88)
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d9347 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u6x0 (d9346 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9344 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b47 : v 47 := u4x1 h.g40.c7365 (neg2 b63) (neg2 b75) b83
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b35 : v 35 := u4x2 h.g49.c8535 (neg2 b63) b49 b83
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b28 : ¬ v 28 := u9x1 (d9297 v h) (neg2 b35) (neg2 b32) (neg2 b42) (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  exact u4x4 h.g46.c8139 b28 b74 b81 b49

theorem d9349 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u6x0 (d9347 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b7 : ¬ v 7 := u6x0 (d9346 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9344 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  have b54 : ¬ v 54 := u5x2 h.g18.c3427 (neg2 b88) b32 b34 b70
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  exact u5x5 h.g5.c633 (neg2 b75) b5 b54 b61 b7

theorem d9350 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  exact u5x5 (d9326 v h) b48 b41 (neg2 b62) b36 (neg2 b85)

theorem d9351 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d9349 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u6x0 (d9347 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b7 : ¬ v 7 := u6x0 (d9346 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9344 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b6 : ¬ v 6 := u8x0 (d9350 v h) (neg2 b1) (neg2 b43) (neg2 b39) (neg2 b62) (neg2 b4) b36 (neg2 b85)
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b5 : v 5 := u4x2 h.g5.c684 (neg2 b76) b6 b7
  have b70 : v 70 := u5x4 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  exact u4x4 h.g41.c7551 (neg2 b70) b47 b77 b40

theorem d9352 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u6x0 (d9338 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u6x0 (d9344 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b7 : ¬ v 7 := u6x0 (d9346 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u6x0 (d9347 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b1 : ¬ v 1 := u6x0 (d9351 v h) (neg2 b42) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  exact u4x4 h.g5.c651 (neg2 b75) b5 b61 b7

theorem d9353 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 75 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b6 : v 6 := u4x1 h.g5.c675 (neg2 b76) (neg2 b50) b7
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b34 : v 34 := u5x1 h.g17.c3289 (neg2 b83) (neg2 b54) (neg2 b61) b69
  have b35 : v 35 := u5x4 h.g18.c3426 (neg2 b88) b32 (neg2 b54) (neg2 b61)
  exact u4x4 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35) (neg2 b49)

theorem d9354 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 39 ∨ v 42 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b49 : v 49 := u4x3 h.g49.c8514 (neg2 b62) b42 b35
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d9355 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 1 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b7 : v 7 := u7x0 (d9353 v h) (neg2 b75) b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b6 : ¬ v 6 := u9x0 (d9354 v h) (neg2 b34) (neg2 b7) (neg2 b39) b42 (neg2 b62) (neg2 b4) b36 (neg2 b85)
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b69 : v 69 := u8x5 (d9345 v h) b6 b5 (neg2 b50) b55 b1 (neg2 b76) b71
  have b64 : ¬ v 64 := u5x4 h.g7.c917 (neg2 b85) b1 (neg2 b50) b6
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b48 : v 48 := u4x1 h.g25.c4265 (neg2 b76) (neg2 b56) (neg2 b70)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b49 : v 49 := u4x1 h.g47.c8340 (neg2 b56) (neg2 b77) (neg2 b84)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b54 : v 54 := u5x2 h.g21.c3794 (neg2 b77) b42 (neg2 b62) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b63 : ¬ v 63 := u4x2 h.g23.c4018 b43 (neg2 b56) b64
  exact u5x5 h.g18.c3423 (neg2 b88) b32 (neg2 b54) b63 b35

theorem d9356 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 1 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u7x0 (d9355 v h) b1 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b54 : v 54 := u5x2 h.g21.c3794 (neg2 b77) b42 (neg2 b62) (neg2 b69)
  have b91 : ¬ v 91 := u4x3 h.g48.c8504 (neg2 b62) b42 (neg2 b77)
  have b68 : ¬ v 68 := u5x4 h.g18.c3428 (neg2 b88) b32 (neg2 b54) b34
  have b41 : v 41 := u4x1 h.g45.c8017 (neg2 b69) (neg2 b76) b91
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d9357 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b34 : ¬ v 34 := u7x0 (d9355 v h) b1 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9356 v h) b1 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : v 6 := u8x0 (d9345 v h) b5 (neg2 b50) b55 b1 b69 (neg2 b76) b71
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  exact u5x5 h.g18.c3428 (neg2 b88) b32 (neg2 b54) b34 (neg2 b68)

theorem d9358 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ v 5 ∨ v 32 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  exact u4x4 h.g38.c7088 b5 b71 (neg2 b82) (neg2 b89)

theorem d9359 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 1 ∨ v 5 ∨ ¬ v 39 ∨ v 32 ∨ ¬ v 50 ∨ v 55 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : v 41 := u8x0 (d9358 v h) b34 b5 b32 b42 (neg2 b76) b71 (neg2 b88)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b7 : v 7 := u4x3 h.g5.c684 (neg2 b76) b6 b5
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  exact u4x4 h.g17.c3312 (neg2 b84) b35 b55 b34

theorem d9360 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x1 h.g37.c6866 (neg2 b62) b32 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b1 : v 1 := u6x0 (d9357 v h) b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b34 : v 34 := u13x0 (d9359 v h) (neg2 b1) b5 (neg2 b39) b32 (neg2 b50) b55 b42 (neg2 b76) b71 (neg2 b29) (neg2 b4) (neg2 b88)
  have b6 : ¬ v 6 := u4x2 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b7 : v 7 := u4x3 h.g5.c684 (neg2 b76) b6 b5
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b82 : v 82 := u5x3 h.g43.c7688 (neg2 b50) b6 (neg2 b76) (neg2 b90)
  have b41 : v 41 := u4x2 h.g42.c7577 b6 b71 (neg2 b90)
  have b33 : v 33 := u4x1 h.g41.c7510 (neg2 b68) (neg2 b82) b91
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d9361 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 5 ∨ ¬ v 32 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b90 : ¬ v 90 := u11x0 (d9314 v h) b6 (neg2 b34) (neg2 b32) (neg2 b76) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b7 : v 7 := u4x3 h.g5.c684 (neg2 b76) b6 b5
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d9362 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ v 33 ∨ v 5 ∨ ¬ v 32 ∨ ¬ v 50 ∨ v 42 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u4x3 h.g5.c684 (neg2 b76) b6 b5
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b90 : ¬ v 90 := u4x0 h.g18.c3491 b34 b33 (neg2 b68)
  exact u4x4 h.g49.c8512 (neg2 b62) b42 b35 b90

theorem d9363 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9360 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b34 : ¬ v 34 := u12x0 (d9361 v h) b5 (neg2 b32) b42 (neg2 b76) b71 (neg2 b29) (neg2 b62) (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b6 : v 6 := u10x0 (d9362 v h) b34 b33 b5 (neg2 b32) (neg2 b50) b42 (neg2 b76) (neg2 b62) (neg2 b4)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b90 : ¬ v 90 := u5x4 h.g43.c7802 (neg2 b54) b34 (neg2 b76) b41
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b63 : ¬ v 63 := u4x2 h.g23.c4100 b46 (neg2 b56) (neg2 b70)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  exact u5x5 h.g7.c921 (neg2 b85) b1 b5 b63 b7

theorem d9364 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 63 ∨ v 57 ∨ v 91 ∨ ¬ v 49 ∨ v 5 ∨ v 34 ∨ v 25 ∨ v 39 ∨ ¬ v 75 ∨ ¬ v 32 ∨ ¬ v 56 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b67 : v 67 := u4x3 h.g23.c4099 b46 (neg2 b56) (neg2 b63)
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b77 : v 77 := u5x2 h.g37.c6983 (neg2 b67) b25 b39 (neg2 b88)
  have b82 : ¬ v 82 := u5x3 h.g40.c7393 (neg2 b64) b5 (neg2 b75) b91
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  exact u4x4 h.g43.c7805 (neg2 b54) b34 b82 (neg2 b90)

theorem d9365 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 5 ∨ v 34 ∨ v 39 ∨ ¬ v 75 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 50 ∨ v 42 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : ¬ v 74 := u4x2 h.g37.c6857 (neg2 b62) b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b57 : ¬ v 57 := u5x3 h.g7.c924 (neg2 b85) b1 b5 b7
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b35 : ¬ v 35 := u16x0 (d9364 v h) (neg2 b63) b57 b91 (neg2 b49) b5 b34 b25 b39 (neg2 b75) (neg2 b32) (neg2 b56) b42 (neg2 b29) (neg2 b62) (neg2 b88)
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b33 : v 33 := u5x2 h.g18.c3489 (neg2 b90) b34 (neg2 b61) b35
  have b26 : v 26 := u4x0 h.g39.c7175 (neg2 b75) b81 (neg2 b89)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9366 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 34 ∨ v 39 ∨ ¬ v 75 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 50 ∨ v 55 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u16x0 (d9365 v h) b5 b34 b39 (neg2 b75) b1 (neg2 b32) (neg2 b56) (neg2 b50) b42 b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : v 49 := u4x3 h.g49.c8514 (neg2 b62) b42 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b48 : v 48 := u4x1 h.g25.c4264 (neg2 b76) (neg2 b56) b68
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d9367 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ v 34 ∨ v 42 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  exact u4x4 h.g18.c3492 (neg2 b90) b34 b33 b35

theorem d9368 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 39 ∨ ¬ v 75 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 40 ∨ ¬ v 50 ∨ v 55 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b5 : v 5 := u17x0 (d9366 v h) b34 b39 (neg2 b75) (neg2 b32) (neg2 b56) (neg2 b50) b55 b42 (neg2 b76) b71 (neg2 b29) (neg2 b62) (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b6 : v 6 := u4x1 h.g5.c675 (neg2 b76) (neg2 b50) b7
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b70 : ¬ v 70 := u4x3 h.g23.c4100 b46 (neg2 b56) (neg2 b63)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  exact u5x5 h.g18.c3454 (neg2 b89) b33 (neg2 b54) b34 b70

theorem d9369 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 75 ∨ ¬ v 85 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 40 ∨ ¬ v 50 ∨ v 55 ∨ v 42 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b34 : v 34 := u17x0 (d9368 v h) b39 (neg2 b75) (neg2 b32) (neg2 b56) (neg2 b40) (neg2 b50) b55 b42 (neg2 b76) b71 (neg2 b29) (neg2 b62) (neg2 b4) b81 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b90 : ¬ v 90 := u11x0 (d9314 v h) b6 (neg2 b34) (neg2 b32) (neg2 b76) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  have b7 : v 7 := u4x3 h.g5.c675 (neg2 b76) b6 (neg2 b50)
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d9370 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b62 : v 62 := u5x0 (d9295 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b42 : ¬ v 42 := u5x0 (d9352 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b32 : v 32 := u5x0 (d9360 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b39 : ¬ v 39 := u5x0 (d9363 v h) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  exact u16x16 (d9369 v h) b39 (neg2 b75) (neg2 b85) (neg2 b32) (neg2 b56) (neg2 b40) (neg2 b50) b55 b42 (neg2 b76) b71 (neg2 b29) (neg2 b62) (neg2 b4) b81 (neg2 b88)

theorem d9371 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 34 ∨ ¬ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u5x4 h.g8.c997 (neg2 b88) b4 (neg2 b50) b6
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  exact u5x5 h.g31.c5120 (neg2 b70) b43 b77 b36 (neg2 b85)

theorem d9372 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b35 : ¬ v 35 := u9x0 (d9371 v h) (neg2 b7) (neg2 b48) (neg2 b34) (neg2 b62) b42 b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u4x3 h.g49.c8514 (neg2 b62) b42 b35
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  exact u11x11 (d9314 v h) (neg2 b90) b6 (neg2 b34) (neg2 b32) (neg2 b76) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)

theorem d9373 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 1 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b48 : v 48 := u5x0 (d9326 v h) b41 (neg2 b62) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d9372 v h) (neg2 b34) (neg2 b62) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  exact u5x5 h.g25.c4315 (neg2 b78) b43 (neg2 b56) (neg2 b63) b69

theorem d9375 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 43 ∨ v 1 ∨ ¬ v 78 ∨ ¬ v 56 ∨ v 55 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x3 h.g6.c715 (neg2 b78) b1 b55 b69
  exact u4x4 h.g23.c4015 b43 (neg2 b56) b57 b64

theorem d9376 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 34 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 56 ∨ ¬ v 40 ∨ ¬ v 76 ∨ ¬ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b91 : ¬ v 91 := u4x3 h.g48.c8504 (neg2 b62) b42 (neg2 b77)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b41 : v 41 := u4x2 h.g43.c7811 (neg2 b54) b34 (neg2 b90)
  have b82 : v 82 := u5x3 h.g43.c7796 (neg2 b54) b34 (neg2 b76) (neg2 b90)
  have b68 : ¬ v 68 := u4x3 h.g18.c3482 (neg2 b90) b34 (neg2 b54)
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b47 : v 47 := u5x1 h.g42.c7555 (neg2 b70) (neg2 b75) (neg2 b82) b91
  have b48 : v 48 := u4x1 h.g25.c4264 (neg2 b76) (neg2 b56) b68
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9377 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 75 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b34 : ¬ v 34 := u8x0 (d9373 v h) b1 (neg2 b62) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b77 : ¬ v 77 := u9x0 (d9376 v h) b34 (neg2 b75) b33 (neg2 b56) (neg2 b40) (neg2 b76) (neg2 b62) b42
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b43 : v 43 := u8x1 (d9375 v h) b77 b1 (neg2 b78) (neg2 b56) b55 b36 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b74 : ¬ v 74 := u5x2 h.g35.c6527 (neg2 b50) b4 b82 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9378 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 1 ∨ v 71 ∨ ¬ v 29 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d9379 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 1 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b34 : v 34 := u5x2 (d9367 v h) b35 b33 b42 (neg2 b62)
  have b6 : v 6 := u11x1 (d9314 v h) (neg2 b90) (neg2 b34) (neg2 b32) (neg2 b76) b71 (neg2 b29) (neg2 b62) b81 (neg2 b88) (neg2 b85)
  exact u4x4 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6) (neg2 b34)

theorem d9380 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b1 : v 1 := u8x0 (d9377 v h) (neg2 b75) (neg2 b62) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u12x0 (d9379 v h) (neg2 b1) b33 (neg2 b76) b71 (neg2 b29) (neg2 b62) b42 (neg2 b32) b81 (neg2 b88) (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b43 : ¬ v 43 := u6x1 (d9378 v h) (neg2 b35) (neg2 b1) b71 (neg2 b29) b42
  have b6 : v 6 := u4x2 h.g4.c513 b4 (neg2 b50) b7
  have b63 : v 63 := u5x3 h.g7.c993 (neg2 b88) b4 (neg2 b50) b7
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b69 : v 69 := u5x4 h.g25.c4315 (neg2 b78) b43 (neg2 b56) (neg2 b63)
  have b77 : ¬ v 77 := u9x0 (d9376 v h) b34 (neg2 b75) b33 (neg2 b56) (neg2 b40) (neg2 b76) (neg2 b62) b42
  exact u4x4 h.g31.c5093 (neg2 b69) b36 b77 (neg2 b85)

theorem d9381 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b75 : ¬ v 75 := u7x0 (d9380 v h) (neg2 b62) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b1 : v 1 := u5x1 h.g27.c4580 (neg2 b50) b75 b36 (neg2 b85)
  have b43 : v 43 := u5x1 h.g28.c4742 (neg2 b56) b75 b36 (neg2 b85)
  have b35 : v 35 := u12x0 (d9379 v h) (neg2 b1) b33 (neg2 b76) b71 (neg2 b29) (neg2 b62) b42 (neg2 b32) b81 (neg2 b88) (neg2 b85)
  exact u6x6 (d9378 v h) (neg2 b35) (neg2 b43) (neg2 b1) b71 (neg2 b29) b42

theorem d9382 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 46 ∨ ¬ v 29 ∨ v 55 ∨ v 75 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b50 : ¬ v 50 := u5x0 h.g46.c8172 b7 b75 b42 b49
  have b70 : ¬ v 70 := u5x0 h.g38.c7058 b46 b77 b84 (neg2 b88)
  have b57 : ¬ v 57 := u5x3 h.g7.c985 (neg2 b88) b4 b56 b70
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d9383 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b35 : ¬ v 35 := u12x0 (d9382 v h) b46 (neg2 b29) b55 b75 (neg2 b1) (neg2 b43) b62 b42 b4 b36 (neg2 b88)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b50 : ¬ v 50 := u5x0 h.g35.c6518 b4 b75 b82 (neg2 b88)
  have b56 : ¬ v 56 := u5x0 h.g36.c6680 b46 b75 b82 (neg2 b88)
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b63 : v 63 := u5x3 h.g21.c3819 (neg2 b85) b36 b56 b42
  have b7 : v 7 := u5x4 h.g7.c987 (neg2 b88) b4 b56 (neg2 b57)
  have b49 : v 49 := u4x1 h.g49.c8541 (neg2 b63) b35 b42
  exact u4x4 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7) (neg2 b49)

theorem d9384 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b29 : ¬ v 29 := u10x0 (d9383 v h) b75 b33 (neg2 b1) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5111 b36 b29 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g34.c6437 b4 b71 b78 (neg2 b88)

theorem d9385 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 75 ∨ ¬ v 1 ∨ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u4x0 h.g27.c4565 b29 b81 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  exact u6x6 (d9139 v h) (neg2 b75) b68 (neg2 b22) b61 b54 (neg2 b1)

theorem d9386 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 68 ∨ ¬ v 75 ∨ ¬ v 1 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x1 h.g5.c649 (neg2 b75) b61 b68
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  exact u4x4 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5) (neg2 b47)

theorem d9387 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 68 ∨ v 54 ∨ v 46 ∨ ¬ v 29 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b74 : ¬ v 74 := u5x0 h.g24.c4201 b46 b54 b48 b68
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  exact u4x4 h.g27.c4547 b22 b74 b81 (neg2 b85)

theorem d9388 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 54 ∨ v 46 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 4 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u9x0 (d9387 v h) b68 b54 b46 (neg2 b29) (neg2 b1) (neg2 b43) b81 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u4x4 h.g39.c7185 b26 b33 b81 b47

theorem d9389 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b71 : ¬ v 71 := u4x1 h.g27.c4556 b22 b81 (neg2 b85)
  exact u6x6 (d9378 v h) (neg2 b35) (neg2 b43) (neg2 b1) b71 (neg2 b29) b42

theorem d9390 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 82 ∨ v 54 ∨ v 46 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b56 : ¬ v 56 := u5x0 h.g36.c6689 b46 (neg2 b74) b82 (neg2 b88)
  have b50 : ¬ v 50 := u5x0 h.g35.c6527 b4 (neg2 b74) b82 (neg2 b88)
  have b63 : v 63 := u5x3 h.g21.c3819 (neg2 b85) b36 b56 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b70 : ¬ v 70 := u5x4 h.g24.c4199 (neg2 b74) b46 b54 (neg2 b63)
  exact u5x5 h.g7.c985 (neg2 b88) b4 b56 (neg2 b57) b70

theorem d9391 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 63 ∨ ¬ v 29 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  exact u4x4 h.g49.c8541 (neg2 b63) b49 b35 b42

theorem d9392 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 25 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u6x0 (d9385 v h) (neg2 b75) (neg2 b1) b81 b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3819 (neg2 b85) b36 b56 b42
  have b7 : ¬ v 7 := u6x0 (d9391 v h) (neg2 b63) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b6 : v 6 := u4x2 h.g5.c657 (neg2 b75) b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b70 : v 70 := u5x4 h.g14.c2929 (neg2 b88) b25 b56 (neg2 b60)
  exact u4x4 h.g45.c8049 (neg2 b70) b48 b34 b84

theorem d9393 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 56 ∨ v 5 ∨ ¬ v 68 ∨ v 46 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : v 49 := u4x3 h.g23.c4101 b46 (neg2 b56) (neg2 b63)
  have b7 : ¬ v 7 := u6x0 (d9391 v h) (neg2 b63) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  exact u5x5 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b84 b91

theorem d9394 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b75 : v 75 := u9x0 (d9384 v h) b33 (neg2 b1) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u6x0 (d9385 v h) (neg2 b75) (neg2 b1) b81 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u11x0 (d9388 v h) b54 b46 (neg2 b29) (neg2 b75) b33 (neg2 b1) (neg2 b43) b4 b81 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b5 : ¬ v 5 := u10x0 (d9389 v h) (neg2 b68) (neg2 b29) b33 (neg2 b1) (neg2 b43) b62 b42 b81 (neg2 b85)
  have b74 : ¬ v 74 := u8x0 (d9390 v h) b82 b54 b46 b42 b36 (neg2 b88) (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b56 : v 56 := u11x0 (d9392 v h) b25 b5 (neg2 b75) (neg2 b1) (neg2 b43) b62 b42 b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u12x0 (d9393 v h) (neg2 b56) b5 (neg2 b68) b46 (neg2 b29) (neg2 b75) b33 (neg2 b1) (neg2 b43) b62 b42
  have b7 : v 7 := u5x4 h.g8.c1002 (neg2 b88) b4 b5 b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3458 b33 b63 (neg2 b68)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  exact u5x5 h.g47.c8344 (neg2 b56) b49 b35 b82 b89

theorem d9395 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 56 ∨ ¬ v 29 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  exact u4x4 h.g48.c8352 (neg2 b56) b49 b35 b42

theorem d9396 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 7 ∨ ¬ v 54 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u6x0 (d9385 v h) (neg2 b75) (neg2 b1) b81 b36 (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3828 (neg2 b85) b36 b63 b42
  have b5 : v 5 := u5x2 h.g8.c1002 (neg2 b88) b4 b63 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b68 : ¬ v 68 := u10x1 (d9389 v h) (neg2 b5) (neg2 b29) b33 (neg2 b1) (neg2 b43) b62 b42 b81 (neg2 b85)
  have b48 : v 48 := u4x2 h.g24.c4246 (neg2 b75) b47 b68
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3460 b33 (neg2 b61) b70
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d9397 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 54 ∨ v 46 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u6x0 (d9385 v h) (neg2 b75) (neg2 b1) b81 b36 (neg2 b85)
  have b7 : ¬ v 7 := u6x0 (d9395 v h) (neg2 b56) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b63 : v 63 := u12x0 (d9396 v h) b7 (neg2 b54) (neg2 b75) b33 (neg2 b1) (neg2 b43) b62 b42 b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u4x3 h.g23.c4101 b46 (neg2 b56) (neg2 b63)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  exact u5x5 (d9386 v h) b61 b68 (neg2 b75) (neg2 b1) (neg2 b43)

theorem d9398 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b75 : v 75 := u9x0 (d9384 v h) b33 (neg2 b1) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u6x0 (d9385 v h) (neg2 b75) (neg2 b1) b81 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b54 : v 54 := u9x0 (d9394 v h) b33 (neg2 b1) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b56 : ¬ v 56 := u12x0 (d9397 v h) (neg2 b54) b46 (neg2 b75) b33 (neg2 b1) (neg2 b43) b62 b42 b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3819 (neg2 b85) b36 b56 b42
  have b41 : v 41 := u5x3 h.g21.c3825 (neg2 b85) b36 b56 b42
  have b7 : ¬ v 7 := u6x0 (d9391 v h) (neg2 b63) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b57 : ¬ v 57 := u5x3 h.g7.c987 (neg2 b88) b4 b56 b7
  have b6 : v 6 := u5x3 h.g7.c990 (neg2 b88) b4 b56 b7
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b82 : ¬ v 82 := u5x0 h.g6.c831 b5 (neg2 b50) b62 b7
  exact u4x4 h.g43.c7806 (neg2 b54) b34 b82 b48

theorem d9399 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 47 ∨ v 5 ∨ v 46 ∨ ¬ v 29 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3819 (neg2 b85) b36 b56 b42
  have b7 : ¬ v 7 := u6x0 (d9391 v h) (neg2 b63) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b49 : v 49 := u4x3 h.g24.c4110 b46 b47 (neg2 b63)
  have b57 : ¬ v 57 := u5x3 h.g7.c987 (neg2 b88) b4 b56 b7
  have b6 : v 6 := u5x3 h.g7.c990 (neg2 b88) b4 b56 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b75 : v 75 := u5x2 h.g35.c6518 (neg2 b50) b4 b82 (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  exact u4x4 h.g24.c4246 (neg2 b75) b47 b48 b68

theorem d9400 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 32 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u8x0 (d9398 v h) (neg2 b1) (neg2 b43) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d9381 v h) b42 (neg2 b32) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b56 : v 56 := u12x0 (d9399 v h) b47 b5 b46 (neg2 b29) (neg2 b1) (neg2 b43) b62 b42 b36 (neg2 b88) (neg2 b85)
  have b7 : ¬ v 7 := u6x0 (d9395 v h) (neg2 b56) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b6 : v 6 := u4x2 h.g4.c522 b4 b5 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  exact u4x4 h.g44.c7860 (neg2 b56) b48 b34 b82

theorem d9401 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5111 b36 b29 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g34.c6437 b4 b71 b78 (neg2 b88)

theorem d9402 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 54 ∨ v 68 ∨ v 1 ∨ v 62 ∨ v 42 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b55 : v 55 := u5x2 h.g6.c712 (neg2 b78) b1 b62 b69
  have b5 : v 5 := u5x2 h.g6.c730 (neg2 b78) b1 b62 b69
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b40 : v 40 := u5x1 h.g21.c3747 (neg2 b75) (neg2 b55) b61 b42
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  exact u5x5 h.g5.c658 (neg2 b76) b6 b54 b61 b68

end Cached8101.SevenCore
