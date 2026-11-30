import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup02

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9695 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 43 ∨ ¬ v 48 ∨ v 78 ∨ ¬ v 27 ∨ v 34 ∨ v 88 ∨ v 29 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u4x3 h.g38.c7093 b5 (neg2 b75) b78
  have b47 : v 47 := u4x3 h.g38.c7095 b5 (neg2 b75) b78
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  exact u4x4 h.g39.c7177 b26 (neg2 b75) (neg2 b82) b88

theorem d9696 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u6x0 (d9682 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u7x0 (d9688 v h) b46 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u7x0 (d9691 v h) b46 (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b25 : ¬ v 25 := u4x1 h.g0.c59 (neg2 b4) (neg2 b6) (neg2 b27)
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b48 : v 48 := u5x0 (d9692 v h) (neg2 b81) b41 b34 b46
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b75 : ¬ v 75 := u10x0 (d9695 v h) b43 (neg2 b48) b78 (neg2 b27) b34 b88 b29 b70 b5
  have b55 : ¬ v 55 := u4x0 h.g36.c6660 b39 b75 b46
  have b53 : ¬ v 53 := u5x0 h.g35.c6603 b25 b75 (neg2 b81) b46
  have b7 : v 7 := u11x1 (d9694 v h) b75 (neg2 b81) b78 b25 b41 b34 b46 b29 b39 b70
  have b62 : v 62 := u7x0 (d9693 v h) b55 (neg2 b48) (neg2 b81) b25 (neg2 b27) b46
  have b42 : v 42 := u4x3 h.g20.c3606 b39 b53 (neg2 b62)
  exact u4x4 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7) (neg2 b42)

theorem d9697 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 46 ∨ ¬ v 36 ∨ ¬ v 32 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u6x0 (d9689 v h) b90 b89 b6 b29 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b56 : ¬ v 56 := u5x0 h.g48.c8350 b49 b35 b42 b89
  have b63 : ¬ v 63 := u5x0 h.g49.c8539 b49 b35 b42 b90
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  have b85 : ¬ v 85 := u5x0 h.g17.c3333 b29 b56 b63 b35
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9698 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c66 (neg2 b1) (neg2 b4) (neg2 b32)
  have b36 : v 36 := u6x0 (d9682 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b46 : v 46 := u6x0 (d9696 v h) (neg2 b32) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b6 : v 6 := u7x0 (d9697 v h) (neg2 b46) (neg2 b36) (neg2 b32) b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3148 b29 b55 b34 b69
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9699 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b88 : ¬ v 88 := u5x3 (d9610 v h) b39 b70 b46 b32
  exact u6x6 (d9622 v h) b39 b46 b88 b32 (neg2 b4) (neg2 b1)

theorem d9700 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 85 ∨ v 29 ∨ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : ¬ v 63 := u4x0 h.g30.c4950 b43 b29 b36
  have b56 : ¬ v 56 := u4x0 h.g29.c4761 b43 b29 b36
  exact u5x5 h.g21.c3817 (neg2 b85) b36 b56 b63 b70

theorem d9701 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 29 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b62 : ¬ v 62 := u4x0 h.g37.c6865 b39 b32 b90
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b7 : v 7 := u6x0 (d9689 v h) b90 b89 b6 b29 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  have b36 : v 36 := u5x0 (d9700 v h) (neg2 b85) b29 b43 b70
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  exact u5x5 h.g17.c3331 (neg2 b85) b29 b56 b63 b70

theorem d9702 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 48 ∨ v 29 ∨ v 43 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4707 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  have b85 : ¬ v 85 := u5x1 (d9700 v h) b36 b29 b43 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9703 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 41 ∨ v 48 ∨ v 32 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 h.g37.c6866 b39 b32 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6650 b32 b39 (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6839 b32 b39 (neg2 b88)
  have b69 : ¬ v 69 := u4x0 h.g38.c7055 b39 b32 (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7028 b32 b39 (neg2 b88)
  have b56 : v 56 := u5x2 h.g22.c3904 (neg2 b88) b39 b41 b70
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b75 : ¬ v 75 := u5x0 h.g5.c631 b5 b54 b61 b68
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d9704 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 81 ∨ v 22 ∨ v 7 ∨ v 55 ∨ v 41 ∨ v 29 ∨ v 43 ∨ v 32 ∨ v 39 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b69 : v 69 := u5x4 h.g16.c3223 (neg2 b81) b32 b55 b62
  have b53 : ¬ v 53 := u5x0 h.g28.c4674 b22 b29 b82 b43
  exact u4x4 h.g20.c3608 b39 b53 b41 (neg2 b69)

theorem d9705 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 55 ∨ v 41 ∨ v 48 ∨ v 29 ∨ v 43 ∨ v 32 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : ¬ v 88 := u7x0 (d9703 v h) b41 b48 b32 b39 b70 b5
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  have b62 : v 62 := u11x0 (d9704 v h) (neg2 b81) b22 b7 b55 b41 b29 b43 b32 b39 b5
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b56 : v 56 := u5x2 h.g22.c3955 (neg2 b90) b41 (neg2 b62) b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b49 : v 49 := u4x3 h.g23.c4023 b43 (neg2 b56) b48
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b47 : v 47 := u4x3 h.g38.c7095 b5 (neg2 b75) b78
  have b91 : v 91 := u5x4 h.g40.c7393 (neg2 b64) b5 (neg2 b75) (neg2 b82)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  exact u4x4 h.g48.c8495 (neg2 b62) b42 b76 (neg2 b91)

theorem d9706 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 74 ∨ v 7 ∨ v 55 ∨ v 41 ∨ v 29 ∨ v 43 ∨ v 39 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  exact u5x5 h.g20.c3715 (neg2 b74) b39 b54 b41 b68

theorem d9707 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 55 ∨ v 48 ∨ ¬ v 6 ∨ v 29 ∨ v 43 ∨ v 32 ∨ v 39 ∨ v 70 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u6x0 (d9702 v h) b48 b29 b43 b70 b5
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b22 : v 22 := u11x0 (d9705 v h) b7 b55 b41 b48 b29 b43 b32 b39 b70 b5
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b62 : v 62 := u9x0 (d9706 v h) (neg2 b74) b7 b55 b41 b29 b43 b39 b5
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b26 : v 26 := u4x2 h.g15.c3004 (neg2 b90) b27 b70
  exact u4x4 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26) (neg2 b40)

theorem d9708 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 29 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u6x0 (d9701 v h) b29 b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b36 : v 36 := u6x0 (d9702 v h) b48 b29 b43 b70 b5
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b7 : v 7 := u11x0 (d9707 v h) b55 b48 (neg2 b6) b29 b43 b32 b39 b70 b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b78 : ¬ v 78 := u5x0 h.g25.c4311 b43 b55 b48 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g36.c6832 b32 b83 b90
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3331 b29 b56 b63 b70
  have b54 : ¬ v 54 := u5x0 h.g35.c6631 b32 b75 b39 b89
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  exact u5x5 h.g24.c4116 (neg2 b71) b43 b54 b61 b49

theorem d9709 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u6x0 (d9701 v h) b29 b39 b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b36 : v 36 := u6x0 (d9702 v h) b48 b29 b43 b70 b5
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b55 : v 55 := u6x0 (d9708 v h) b29 b39 b70 (neg2 b4) (neg2 b1)
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b78 : v 78 := u4x2 h.g38.c7094 b5 (neg2 b75) (neg2 b89)
  exact u4x4 h.g30.c4947 (neg2 b63) b43 b29 (neg2 b78)

theorem d9710 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 90 ∨ v 89 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 h.g5.c657 b5 b6 b7
  have b77 : ¬ v 77 := u4x0 h.g6.c711 b7 b5 b6
  have b84 : ¬ v 84 := u4x0 h.g7.c900 b7 b5 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c684 b6 b5 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c846 b5 b6 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1089 b7 b5 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c873 b6 b5 b7
  have b64 : ¬ v 64 := u5x0 h.g40.c7381 b5 b77 b84 b91
  have b57 : ¬ v 57 := u5x0 h.g48.c8353 b7 b76 b83 b90
  have b50 : ¬ v 50 := u5x0 h.g46.c8164 b7 b75 b82 b89
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d9711 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 6 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b62 : ¬ v 62 := u4x0 h.g37.c6865 b39 b32 b90
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b7 : v 7 := u6x0 (d9710 v h) b36 b90 b89 b6 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b81 : ¬ v 81 := u5x0 h.g16.c3225 b32 b55 b62 b35
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  have b69 : ¬ v 69 := u4x0 h.g31.c5094 b36 b77 b43
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  exact u5x5 h.g14.c2845 (neg2 b85) b22 b56 b63 b70

theorem d9712 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 90 ∨ v 89 ∨ v 6 ∨ v 43 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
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
  exact u4x4 h.g22.c4006 b43 b50 b57 b64

theorem d9713 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b62 : ¬ v 62 := u4x0 h.g37.c6865 b39 b32 b90
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b36 : v 36 := u6x0 (d9711 v h) b6 b39 b70 (neg2 b4) (neg2 b1)
  have b7 : v 7 := u6x0 (d9712 v h) b90 b89 b6 b43 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b81 : ¬ v 81 := u5x0 h.g16.c3225 b32 b55 b62 b35
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b74 : ¬ v 74 := u5x0 h.g20.c3711 b39 b54 b61 b42
  have b63 : ¬ v 63 := u5x0 h.g49.c8539 b49 b35 b42 b90
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b88 : ¬ v 88 := u5x0 h.g18.c3414 b32 b56 b63 b35
  have b22 : v 22 := u4x0 h.g27.c4546 b74 b81 b88
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7) (neg2 b28)

theorem d9714 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 74 ∨ v 55 ∨ v 7 ∨ v 34 ∨ v 48 ∨ v 32 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b61 : v 61 := u5x3 h.g20.c3709 (neg2 b74) b39 b54 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  exact u4x4 h.g37.c6838 (neg2 b61) b32 b39 b90

theorem d9715 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 55 ∨ v 7 ∨ v 36 ∨ v 34 ∨ v 48 ∨ v 43 ∨ ¬ v 46 ∨ v 32 ∨ v 39 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u10x0 (d9714 v h) (neg2 b74) b55 b7 b34 b48 b32 b39 b70 b5
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b88 : ¬ v 88 := u4x3 h.g37.c6866 (neg2 b62) b39 b32
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b82 : v 82 := u5x3 h.g44.c7850 (neg2 b56) b48 (neg2 b76) (neg2 b90)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b89 : ¬ v 89 := u4x3 h.g38.c7097 b5 (neg2 b75) (neg2 b82)
  have b47 : v 47 := u4x3 h.g38.c7098 b5 (neg2 b75) (neg2 b82)
  have b26 : v 26 := u4x0 h.g39.c7177 (neg2 b75) (neg2 b82) b88
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b25 : v 25 := u5x1 h.g35.c6613 (neg2 b53) (neg2 b74) b39 b89
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b46) (neg2 b26) (neg2 b47)

theorem d9716 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 7 ∨ v 36 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u5x0 (d9713 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b74 : ¬ v 74 := u12x0 (d9715 v h) b55 b7 b36 b34 b48 b43 (neg2 b46) b32 b39 b70 b5
  have b22 : v 22 := u4x0 h.g27.c4554 b74 b36 b43
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b81 : v 81 := u4x2 h.g43.c7671 b27 b34 b48
  have b28 : v 28 := u5x4 h.g13.c2745 (neg2 b81) b25 b55 b27
  have b35 : v 35 := u5x4 h.g16.c3231 (neg2 b81) b32 b55 b34
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9717 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u5x0 (d9713 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b55 : v 55 := u7x0 (d9716 v h) b7 b36 b39 b70 (neg2 b4) (neg2 b1)
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b82 : ¬ v 82 := u4x2 h.g38.c7097 b5 (neg2 b75) (neg2 b89)
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : ¬ v 90 := u5x0 h.g18.c3469 b34 b56 (neg2 b61) b70
  exact u4x4 h.g37.c6838 (neg2 b61) b32 b39 b90

theorem d9718 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u5x0 (d9713 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u6x0 (d9717 v h) b36 b39 b70 (neg2 b4) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b54 : ¬ v 54 := u4x1 h.g16.c3132 b32 b34 b35
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b62 : ¬ v 62 := u4x0 h.g37.c6865 b39 b32 b90
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b68 : ¬ v 68 := u4x0 h.g37.c7027 b32 b39 b91
  have b69 : ¬ v 69 := u4x0 h.g38.c7054 b39 b32 b91
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b22 : v 22 := u5x1 h.g28.c4662 (neg2 b53) b75 b36 b43
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b25 : v 25 := u5x1 h.g35.c6616 (neg2 b53) b32 b82 b89
  exact u4x4 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4) (neg2 b25)

theorem d9719 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u5x0 (d9698 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b46 : v 46 := u5x0 (d9699 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b29 : v 29 := u5x0 (d9709 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u5x0 (d9713 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b36 : v 36 := u5x0 (d9718 v h) b39 b70 (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b88 : ¬ v 88 := u7x0 (d9703 v h) b41 b48 b32 b39 b70 b5
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  have b74 : ¬ v 74 := u5x0 h.g20.c3715 b39 b54 b41 b68
  have b81 : ¬ v 81 := u5x0 h.g16.c3229 b32 b55 b34 b69
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d9720 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 32 ∨ v 29 ∨ v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 70 ∨ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : v 7 := u6x0 (d9689 v h) b90 b89 b6 b29 b5
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b43 : v 43 := u5x3 (d9700 v h) b36 (neg2 b85) b29 b70
  have b81 : ¬ v 81 := u5x2 (d8935 v h) b29 b84 b36 (neg2 b85)
  have b88 : ¬ v 88 := u5x3 (d9295 v h) b62 (neg2 b4) b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4571 b29 b36 (neg2 b85)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b74 : ¬ v 74 := u5x0 h.g24.c4195 b46 b54 b61 b68
  exact u4x4 h.g39.c7165 b26 b74 b81 b88

theorem d9721 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 41 ∨ v 34 ∨ v 29 ∨ v 36 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3148 b29 b55 b34 b69
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9722 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 29 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u9x0 (d9720 v h) (neg2 b32) b29 b46 b36 (neg2 b39) b70 b5 (neg2 b4)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : v 48 := u7x0 (d9721 v h) b41 b34 b29 b36 b70 b5
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b88 : ¬ v 88 := u6x1 (d9590 v h) b43 b36 b29 (neg2 b4) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4572 b29 b36 b43
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  exact u4x4 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6) (neg2 b27)

theorem d9723 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 7 ∨ v 90 ∨ v 89 ∨ v 32 ∨ v 29 ∨ v 46 ∨ v 36 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b74 : ¬ v 74 := u5x0 h.g24.c4197 b46 b54 b61 b49
  have b81 : ¬ v 81 := u5x0 h.g25.c4386 b46 b55 b62 b49
  have b28 : v 28 := u4x0 h.g46.c8139 b74 b81 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b25 : ¬ v 25 := u4x1 h.g0.c60 (neg2 b4) (neg2 b7) (neg2 b28)
  have b67 : ¬ v 67 := u5x0 h.g37.c6996 b25 b32 b84 b46
  have b60 : ¬ v 60 := u5x0 h.g29.c4867 b22 b29 b36 b90
  have b53 : ¬ v 53 := u5x0 h.g28.c4678 b22 b29 b36 b89
  exact u4x4 h.g23.c4087 b46 b53 b60 b67

theorem d9724 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 29 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u6x0 (d9722 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : v 7 := u6x0 (d9689 v h) b90 b89 b6 b29 b5
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b49 : v 49 := u10x0 (d9723 v h) (neg2 b7) b90 b89 b32 b29 b46 b36 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c111 (neg2 b1) (neg2 b7) (neg2 b49)
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b85 : ¬ v 85 := u5x1 (d9700 v h) b36 b29 b43 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4303 b43 b55 b62 b69
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9726 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ ¬ v 88 ∨ v 48 ∨ v 41 ∨ v 32 ∨ v 46 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  exact u4x4 h.g38.c7096 b5 (neg2 b75) (neg2 b82) b85

theorem d9727 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 55 ∨ v 48 ∨ v 41 ∨ v 32 ∨ v 29 ∨ v 46 ∨ v 36 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b85 : ¬ v 85 := u4x3 h.g27.c4571 b22 b29 b36
  have b56 : ¬ v 56 := u8x0 (d9726 v h) b85 (neg2 b88) b48 b41 b32 b46 b5
  have b63 : v 63 := u5x3 h.g18.c3412 (neg2 b88) b32 b56 b70
  have b61 : ¬ v 61 := u5x3 h.g18.c3415 (neg2 b88) b32 b56 b70
  have b83 : v 83 := u5x3 h.g37.c6887 (neg2 b63) b46 b32 (neg2 b88)
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  have b69 : v 69 := u5x4 h.g26.c4441 (neg2 b83) b48 b55 (neg2 b63)
  exact u5x5 h.g45.c8007 (neg2 b69) b41 b77 (neg2 b83) b48

theorem d9728 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 74 ∨ v 7 ∨ v 55 ∨ v 48 ∨ v 32 ∨ v 46 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b68 : ¬ v 68 := u4x0 h.g37.c7023 b32 b84 b46
  have b54 : ¬ v 54 := u4x0 h.g36.c6645 b32 b82 b46
  exact u5x5 h.g24.c4201 (neg2 b74) b46 b54 b48 b68

theorem d9729 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 55 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 6 ∨ v 32 ∨ v 29 ∨ v 46 ∨ v 36 ∨ v 70 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b22 : v 22 := u11x0 (d9727 v h) b7 b55 b48 b41 b32 b29 b46 b36 b70 b5
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b62 : v 62 := u8x0 (d9728 v h) (neg2 b74) b7 b55 b48 b32 b46 b5
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u5x2 h.g22.c3955 (neg2 b90) b41 (neg2 b62) b70
  have b26 : v 26 := u4x2 h.g15.c3004 (neg2 b90) b27 b70
  have b82 : v 82 := u4x3 h.g36.c6699 (neg2 b56) b46 b32
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26)
  exact u4x4 h.g38.c7098 b5 (neg2 b75) (neg2 b82) b47

theorem d9730 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 43 ∨ v 29 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b6 : v 6 := u6x0 (d9724 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b34 : v 34 := u7x2 (d9721 v h) b48 b41 b29 b36 b70 b5
  have b32 : ¬ v 32 := u6x0 (d9722 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b7 : v 7 := u12x0 (d9729 v h) b55 (neg2 b43) b41 (neg2 b6) b32 b29 b46 b36 b70 b5 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4104 b46 b48 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b85 : ¬ v 85 := u5x0 h.g21.c3823 b36 b56 b41 b70
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9731 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 29 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u6x0 (d9724 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b55 : v 55 := u7x0 (d9730 v h) (neg2 b43) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b42 : v 42 := u4x3 h.g19.c3537 b36 (neg2 b55) b41
  have b84 : v 84 := u7x5 (d8887 v h) b5 b70 (neg2 b89) (neg2 b75) (neg2 b55) b36
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  exact u4x4 h.g30.c4921 (neg2 b62) b36 b29 b90

theorem d9732 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b32 : ¬ v 32 := u6x0 (d9722 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d9731 v h) b29 b46 b70 (neg2 b4) (neg2 b1)
  have b8 : v 8 := u4x0 h.g27.c4518 b29 b36 b43
  have b22 : v 22 := u4x0 h.g27.c4572 b29 b36 b43
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  have b11 : ¬ v 11 := u4x3 h.g0.c3 (neg2 b1) (neg2 b8) (neg2 b4)
  have b79 : ¬ v 79 := u6x0 (d9516 v h) (neg2 b8) b69 b55 b62 (neg2 b22)
  exact u4x4 h.g35.c6483 b11 b32 b79 b46

theorem d9733 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 43 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u5x0 (d9732 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u6x0 (d9710 v h) b36 b90 b89 b6 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b63 : ¬ v 63 := u6x1 (d9391 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b56 : ¬ v 56 := u6x1 (d9395 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b74 : ¬ v 74 := u5x0 h.g24.c4197 b46 b54 b61 b49
  have b88 : ¬ v 88 := u5x0 h.g18.c3412 b32 b56 b63 b70
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u4x4 h.g27.c4552 b22 b74 b36 b88

theorem d9734 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u5x0 (d9732 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u6x0 (d9733 v h) (neg2 b43) b46 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b81 : ¬ v 81 := u5x1 (d9692 v h) b48 b41 b34 b46
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b74 : ¬ v 74 := u5x0 h.g24.c4201 b46 b54 b48 b68
  exact u4x4 h.g27.c4546 b22 b74 b81 b88

theorem d9735 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u5x0 (d9734 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b29 : v 29 := u5x0 (d9732 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u6x0 (d9710 v h) b36 b90 b89 b6 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b69 : ¬ v 69 := u4x0 h.g31.c5094 b36 b77 b43
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b78 : ¬ v 78 := u5x0 h.g25.c4303 b43 b55 b62 b69
  have b63 : ¬ v 63 := u4x0 h.g37.c6888 b46 b32 b83
  have b56 : ¬ v 56 := u4x0 h.g36.c6699 b46 b32 b82
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  exact u5x5 h.g21.c3819 (neg2 b85) b36 b56 b63 b42

theorem d9736 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 74 ∨ v 7 ∨ v 55 ∨ v 41 ∨ v 34 ∨ v 32 ∨ v 46 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b68 : ¬ v 68 := u4x0 h.g37.c7023 b32 b84 b46
  have b54 : ¬ v 54 := u4x0 h.g36.c6645 b32 b82 b46
  have b61 : v 61 := u5x3 h.g24.c4195 (neg2 b74) b46 b54 b68
  have b63 : ¬ v 63 := u5x3 h.g24.c4198 (neg2 b74) b46 b54 b68
  have b83 : v 83 := u4x2 h.g36.c6834 (neg2 b61) b32 b46
  have b91 : ¬ v 91 := u5x0 h.g8.c1081 b7 b5 b63 b70
  have b69 : v 69 := u5x4 h.g17.c3277 (neg2 b83) b34 b55 b62
  exact u5x5 h.g45.c8023 (neg2 b69) b41 b34 (neg2 b83) b91

theorem d9737 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 76 ∨ v 71 ∨ v 7 ∨ v 41 ∨ v 34 ∨ v 32 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b84 : v 84 := u4x2 h.g37.c7023 (neg2 b68) b32 b46
  exact u4x4 h.g45.c8060 b7 b71 (neg2 b84) (neg2 b91)

theorem d9738 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 55 ∨ v 41 ∨ v 34 ∨ v 43 ∨ v 32 ∨ v 46 ∨ v 36 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b62 : v 62 := u10x0 (d9736 v h) (neg2 b74) b7 b55 b41 b34 b32 b46 b70 b5
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b68 : ¬ v 68 := u8x0 (d9737 v h) (neg2 b76) b71 b7 b41 b34 b32 b46
  have b54 : v 54 := u5x2 h.g21.c3766 (neg2 b76) b41 (neg2 b62) b68
  have b82 : v 82 := u4x2 h.g36.c6645 (neg2 b54) b32 b46
  have b89 : v 89 := u5x4 h.g43.c7801 (neg2 b54) b34 (neg2 b76) b41
  exact u4x4 h.g38.c7088 b5 b71 (neg2 b82) (neg2 b89)

theorem d9739 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 34 ∨ v 43 ∨ v 32 ∨ v 46 ∨ v 36 ∨ v 70 ∨ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u4x3 (d9370 v h) (neg2 b4) b36 (neg2 b88)
  have b56 : v 56 := u5x2 h.g18.c3418 (neg2 b88) b32 b34 b70
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  exact u4x4 h.g28.c4743 (neg2 b56) b43 b75 b36

theorem d9740 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 88 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 39 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d9741 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u5x0 (d9732 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b43 : ¬ v 43 := u5x0 (d9734 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b6 : v 6 := u5x0 (d9735 v h) b46 b70 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b88 : ¬ v 88 := u9x0 (d9739 v h) b34 b43 b32 b46 b36 b70 b5 (neg2 b4)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b7 : ¬ v 7 := u7x0 (d9740 v h) b88 (neg2 b6) (neg2 b29) (neg2 b39) (neg2 b4) (neg2 b1)
  have b55 : v 55 := u11x2 (d9738 v h) b22 b7 b41 b34 b43 b32 b46 b36 b70 b5
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b84 : v 84 := u7x5 (d8887 v h) b5 b70 (neg2 b89) (neg2 b75) (neg2 b55) b36
  have b85 : ¬ v 85 := u5x0 h.g21.c3832 b36 (neg2 b55) b41 b70
  exact u4x4 h.g45.c8059 b7 b71 (neg2 b84) b85

theorem d9742 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ v 36 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 h.g30.c4923 b36 b29 b43
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4707 b29 b36 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4896 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  have b85 : ¬ v 85 := u5x1 (d9700 v h) b36 b29 b43 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4303 b43 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9743 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b46 : v 46 := u4x0 (d9741 v h) b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b29 : v 29 := u5x0 (d9742 v h) b43 b36 b70 b5
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b7 : v 7 := u6x0 (d9710 v h) b36 b90 b89 b6 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b85 : ¬ v 85 := u5x0 h.g21.c3817 b36 b56 b63 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9744 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u4x0 (d9719 v h) b70 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b46 : v 46 := u4x0 (d9741 v h) b70 (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b29 : v 29 := u5x0 (d9742 v h) b43 b36 b70 b5
  have b6 : v 6 := u4x0 (d9743 v h) b70 (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b85 : ¬ v 85 := u5x0 h.g21.c3823 b36 b56 b41 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d9745 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 85 ∨ v 55 ∨ v 49 ∨ v 35 ∨ v 6 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b78 : ¬ v 78 := u5x0 h.g16.c3147 b29 b55 (neg2 b61) b35
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  exact u5x5 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b83) (neg2 b90)

theorem d9746 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 49 ∨ v 35 ∨ v 36 ∨ ¬ v 77 ∨ v 29 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u5x2 h.g25.c4277 (neg2 b77) b49 b61 (neg2 b70)
  have b47 : v 47 := u5x2 h.g25.c4295 (neg2 b77) b49 b61 (neg2 b70)
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b34 : v 34 := u4x2 h.g15.c3051 b29 (neg2 b54) b35
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b33 : v 33 := u4x1 h.g38.c7106 b5 (neg2 b82) (neg2 b89)
  have b76 : v 76 := u5x2 h.g39.c7196 (neg2 b57) b5 (neg2 b82) (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  exact u4x4 h.g45.c8040 (neg2 b70) b48 (neg2 b76) b84

theorem d9747 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 36 ∨ ¬ v 43 ∨ v 74 ∨ ¬ v 77 ∨ ¬ v 32 ∨ v 39 ∨ v 29 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u4x1 h.g6.c711 (neg2 b77) b5 b6
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b61 : v 61 := u8x0 (d9746 v h) b49 b35 b36 (neg2 b77) b29 (neg2 b70) b5
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u9x2 (d9745 v h) (neg2 b61) b85 b49 b35 b6 b36 b29 b5
  have b48 : v 48 := u5x3 h.g25.c4283 (neg2 b77) b49 b54 (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g25.c4280 (neg2 b77) b49 b54 (neg2 b70)
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b27 : v 27 := u4x0 h.g42.c7655 b74 (neg2 b83) (neg2 b90)
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b88 : ¬ v 88 := u5x0 h.g22.c3908 b39 (neg2 b55) b63 (neg2 b69)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  exact u4x4 h.g27.c4561 b22 (neg2 b71) b36 b88

theorem d9748 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 84 ∨ v 48 ∨ v 36 ∨ ¬ v 43 ∨ ¬ v 77 ∨ v 29 ∨ v 46 ∨ ¬ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u5x0 h.g26.c4391 b46 b55 b48 (neg2 b70)
  have b49 : v 49 := u5x1 h.g26.c4472 (neg2 b84) b55 b48 (neg2 b70)
  have b85 : ¬ v 85 := u5x4 (d9160 v h) b29 (neg2 b77) b81 b36
  have b7 : ¬ v 7 := u4x2 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b49)
  exact u4x4 h.g45.c8068 b7 (neg2 b77) (neg2 b84) b85

theorem d9749 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 43 ∨ v 39 ∨ v 29 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b74 : ¬ v 74 := u4x2 h.g38.c7074 (neg2 b70) b46 b39
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b32 : v 32 := u4x2 h.g38.c7083 (neg2 b70) b46 b39
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u10x0 (d9747 v h) b36 (neg2 b43) b74 (neg2 b77) (neg2 b32) b39 b29 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b55 : v 55 := u10x0 (d9748 v h) (neg2 b84) b48 b36 (neg2 b43) (neg2 b77) b29 b46 (neg2 b70) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 h.g28.c4733 (neg2 b55) b36 b29
  have b75 : v 75 := u4x2 h.g36.c6660 (neg2 b55) b39 b46
  have b7 : v 7 := u4x0 h.g45.c8068 (neg2 b77) (neg2 b84) b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7096 b5 (neg2 b75) b85
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  exact u5x5 h.g47.c8319 (neg2 b55) b42 b35 b82 b49

theorem d9750 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 77 ∨ ¬ v 32 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b54 : ¬ v 54 := u6x3 (d9274 v h) b42 (neg2 b32) b49 (neg2 b77) (neg2 b4)
  have b61 : ¬ v 61 := u5x0 h.g48.c8478 b35 (neg2 b77) b42 b49
  exact u4x4 h.g25.c4278 (neg2 b77) b49 b54 b61

theorem d9751 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 39 ∨ v 29 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b32 : v 32 := u4x2 h.g38.c7083 (neg2 b70) b46 b39
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u7x0 (d9749 v h) (neg2 b43) b39 b29 b46 (neg2 b4) (neg2 b1)
  have b7 : ¬ v 7 := u7x0 (d9750 v h) (neg2 b36) (neg2 b43) (neg2 b77) (neg2 b32) (neg2 b4) (neg2 b1)
  have b6 : v 6 := u4x3 h.g6.c711 (neg2 b77) b7 b5
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  exact u4x4 h.g45.c8055 (neg2 b70) b48 b34 b41

theorem d9752 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 42 ∨ v 6 ∨ v 78 ∨ ¬ v 84 ∨ ¬ v 77 ∨ v 39 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g37.c6849 (neg2 b62) b39 b46
  have b90 : v 90 := u5x4 h.g48.c8500 (neg2 b62) b42 (neg2 b77) (neg2 b84)
  exact u4x4 h.g42.c7580 b6 (neg2 b76) b78 (neg2 b90)

theorem d9753 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 78 ∨ ¬ v 84 ∨ ¬ v 36 ∨ v 39 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b32 : v 32 := u4x2 h.g38.c7083 (neg2 b70) b46 b39
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u4x1 h.g6.c711 (neg2 b77) b5 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b62 : ¬ v 62 := u8x0 (d9752 v h) b42 b6 b78 (neg2 b84) (neg2 b77) b39 b46
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b75 : v 75 := u4x2 h.g36.c6660 (neg2 b55) b39 b46
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  exact u4x4 h.g38.c7094 b5 (neg2 b75) b78 (neg2 b89)

theorem d9754 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 41 ∨ v 34 ∨ v 43 ∨ v 39 ∨ v 29 ∨ v 46 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b57 : ¬ v 57 := u4x3 h.g6.c708 (neg2 b77) b7 b5
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  have b91 : ¬ v 91 := u4x3 h.g45.c8069 b7 (neg2 b77) (neg2 b84)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b76 : v 76 := u4x2 h.g37.c6849 (neg2 b62) b39 b46
  have b68 : ¬ v 68 := u5x4 h.g17.c3338 (neg2 b85) b29 b56 b34
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b54 : ¬ v 54 := u5x2 h.g17.c3289 (neg2 b83) b34 (neg2 b61) b69
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d9755 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 29 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b32 : v 32 := u4x2 h.g38.c7083 (neg2 b70) b46 b39
  have b77 : v 77 := u4x2 h.g38.c7065 (neg2 b70) b46 b39
  have b43 : ¬ v 43 := u6x0 (d9751 v h) b39 b29 b46 (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x3 h.g31.c5139 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b6 : v 6 := u8x0 (d9753 v h) b78 (neg2 b84) (neg2 b36) b39 b46 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b7 : v 7 := u9x0 (d9754 v h) b41 b34 b43 b39 b29 b46 (neg2 b70) b5
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  exact u4x4 h.g21.c3798 (neg2 b77) b42 b54 b41

theorem d9756 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 6 ∨ v 46 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u4x0 h.g6.c711 b7 b5 b6
  have b84 : ¬ v 84 := u4x0 h.g7.c900 b7 b5 b6
  exact u4x4 h.g38.c7059 (neg2 b70) b46 b77 b84

theorem d9757 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 49 ∨ v 42 ∨ ¬ v 7 ∨ v 36 ∨ v 29 ∨ v 46 ∨ ¬ v 70 ∨ v 5 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b77 : ¬ v 77 := u8x4 (d9746 v h) b61 b49 b35 b36 b29 (neg2 b70) b5
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  exact u4x4 h.g38.c7059 (neg2 b70) b46 b77 b84

theorem d9758 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 84 ∨ v 49 ∨ v 42 ∨ v 6 ∨ v 36 ∨ v 29 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u4x3 h.g26.c4473 (neg2 b84) b49 b55
  have b62 : v 62 := u5x3 h.g26.c4466 (neg2 b84) b49 b55 (neg2 b70)
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b41 : v 41 := u4x2 h.g42.c7585 b6 (neg2 b76) b85
  have b82 : v 82 := u5x3 h.g43.c7688 (neg2 b50) b6 (neg2 b76) (neg2 b90)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g41.c7548 (neg2 b70) b47 b77 (neg2 b82)

theorem d9759 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 29 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u5x0 (d9755 v h) b29 b46 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u5x0 (d9756 v h) b6 b46 (neg2 b70) b5
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b32 : ¬ v 32 := u10x0 (d9757 v h) b49 b42 (neg2 b7) b36 b29 b46 (neg2 b70) b5 (neg2 b4)
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b55 : v 55 := u8x0 (d9758 v h) (neg2 b84) b49 b42 b6 b36 b29 (neg2 b70)
  have b85 : ¬ v 85 := u4x3 h.g28.c4733 (neg2 b55) b36 b29
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b78 : v 78 := u4x2 h.g38.c7094 b5 (neg2 b75) (neg2 b89)
  have b83 : v 83 := u5x3 h.g39.c7202 (neg2 b57) b5 (neg2 b75) (neg2 b89)
  have b47 : v 47 := u5x2 h.g26.c4484 (neg2 b84) b49 b62 (neg2 b70)
  have b33 : v 33 := u5x2 h.g16.c3161 (neg2 b78) b29 b62 (neg2 b68)
  have b48 : v 48 := u4x1 h.g45.c8034 (neg2 b70) b77 (neg2 b83)
  have b34 : v 34 := u4x1 h.g42.c7591 b6 (neg2 b83) b85
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9760 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b39 : v 39 := u5x0 (d9755 v h) b29 b46 (neg2 b4) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b6 : v 6 := u5x0 (d9759 v h) b29 b46 (neg2 b4) (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b34 : v 34 := u4x2 h.g45.c8055 (neg2 b70) b48 b41
  have b32 : ¬ v 32 := u4x1 h.g0.c80 (neg2 b4) (neg2 b6) (neg2 b34)
  have b81 : ¬ v 81 := u4x3 h.g38.c7080 (neg2 b70) b46 b32
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b85 : ¬ v 85 := u5x4 (d9160 v h) b29 (neg2 b77) b81 b36
  have b55 : v 55 := u10x0 (d9748 v h) (neg2 b84) b48 b36 (neg2 b43) (neg2 b77) b29 b46 (neg2 b70) (neg2 b1)
  have b7 : v 7 := u4x0 h.g45.c8068 (neg2 b77) (neg2 b84) b85
  have b42 : v 42 := u4x3 h.g19.c3537 b36 (neg2 b55) b41
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d9761 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 35 ∨ v 42 ∨ ¬ v 84 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u5x0 h.g47.c8322 b42 b35 (neg2 b84) b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  exact u5x5 h.g26.c4466 (neg2 b84) b49 b55 b62 (neg2 b70)

theorem d9762 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 77 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 6 ∨ v 36 ∨ ¬ v 84 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b34 : v 34 := u4x3 h.g17.c3312 (neg2 b84) b35 b55
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b90 : v 90 := u5x4 h.g48.c8500 (neg2 b62) b42 (neg2 b77) (neg2 b84)
  have b40 : v 40 := u4x2 h.g21.c3813 (neg2 b77) b42 (neg2 b62)
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b68 : v 68 := u5x4 h.g5.c676 (neg2 b76) b6 b5 b61
  have b41 : v 41 := u5x3 h.g43.c7694 (neg2 b50) b6 (neg2 b76) (neg2 b90)
  have b82 : v 82 := u5x3 h.g43.c7688 (neg2 b50) b6 (neg2 b76) (neg2 b90)
  have b89 : v 89 := u5x4 h.g47.c8284 (neg2 b54) b35 (neg2 b77) (neg2 b84)
  have b33 : v 33 := u4x1 h.g41.c7511 (neg2 b68) (neg2 b82) (neg2 b89)
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d9763 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u4x0 (d9760 v h) b46 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u4x3 h.g38.c7083 (neg2 b70) b46 b32
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u5x0 (d9756 v h) b6 b46 (neg2 b70) b5
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : v 49 := u5x0 (d9761 v h) b35 b42 (neg2 b84) (neg2 b70)
  have b43 : ¬ v 43 := u4x1 h.g1.c111 (neg2 b1) (neg2 b7) (neg2 b49)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b55 : v 55 := u9x0 (d9762 v h) (neg2 b77) b43 b35 b42 b6 b36 (neg2 b84) b5
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b83 : v 83 := u5x3 h.g39.c7202 (neg2 b57) b5 (neg2 b75) (neg2 b89)
  exact u4x4 h.g42.c7574 b6 b71 (neg2 b83) (neg2 b90)

theorem d9764 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 43 ∨ v 41 ∨ v 34 ∨ v 36 ∨ v 32 ∨ v 46 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b57 : ¬ v 57 := u4x3 h.g6.c708 (neg2 b77) b7 b5
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  have b91 : ¬ v 91 := u4x3 h.g45.c8069 b7 (neg2 b77) (neg2 b84)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b83 : v 83 := u4x2 h.g36.c6834 (neg2 b61) b32 b46
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b69 : ¬ v 69 := u5x4 h.g21.c3824 (neg2 b85) b36 b56 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b54 : ¬ v 54 := u5x2 h.g17.c3289 (neg2 b83) b34 (neg2 b61) b69
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d9765 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u4x0 (d9760 v h) b46 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u4x3 h.g38.c7083 (neg2 b70) b46 b32
  have b84 : v 84 := u4x3 h.g38.c7077 (neg2 b70) b46 b32
  have b36 : ¬ v 36 := u4x1 h.g0.c87 (neg2 b1) (neg2 b4) (neg2 b39)
  have b6 : v 6 := u4x0 (d9763 v h) b46 (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b48 : v 48 := u4x1 h.g45.c8055 (neg2 b70) b34 b41
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b7 : v 7 := u9x0 (d9764 v h) b43 b41 b34 b36 b32 b46 (neg2 b70) b5
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  exact u5x5 (d9761 v h) b49 b35 b42 (neg2 b84) (neg2 b70)

theorem d9766 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 32 ∨ v 42 ∨ v 49 ∨ v 39 ∨ v 78 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  exact u4x4 h.g42.c7580 b6 (neg2 b76) b78 (neg2 b90)

theorem d9767 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x3 h.g31.c5139 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b7 : v 7 := u4x1 h.g7.c900 (neg2 b84) b5 b6
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u7x0 (d9766 v h) b32 b42 b49 b39 b78 b6
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  exact u4x4 h.g38.c7094 b5 (neg2 b75) b78 (neg2 b89)

theorem d9768 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 49 ∨ v 71 ∨ ¬ v 77 ∨ v 39 ∨ v 32 ∨ v 6 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  exact u5x5 h.g25.c4277 (neg2 b77) b49 b54 b61 (neg2 b70)

theorem d9769 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 35 ∨ v 49 ∨ v 36 ∨ v 39 ∨ v 32 ∨ v 6 ∨ v 43 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b78 : v 78 := u9x0 (d9768 v h) b49 b71 (neg2 b77) b39 b32 b6 (neg2 b70) b5
  have b63 : ¬ v 63 := u5x3 h.g25.c4307 (neg2 b78) b43 b55 (neg2 b70)
  have b62 : v 62 := u5x3 h.g25.c4305 (neg2 b78) b43 b55 b49
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b83 : ¬ v 83 := u4x2 h.g42.c7583 b6 (neg2 b76) (neg2 b90)
  have b91 : v 91 := u4x3 h.g37.c7027 (neg2 b68) b32 b39
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b56 : v 56 := u4x2 h.g18.c3495 (neg2 b91) b35 b63
  exact u4x4 h.g25.c4287 (neg2 b77) b49 (neg2 b56) b61

theorem d9770 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 39 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u4x0 (d9767 v h) b6 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b7 : v 7 := u4x1 h.g6.c711 (neg2 b77) b5 b6
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b78 : v 78 := u9x0 (d9768 v h) b49 b71 (neg2 b77) b39 b32 b6 (neg2 b70) b5
  have b55 : v 55 := u10x0 (d9769 v h) b35 b49 b36 b39 b32 b6 b43 (neg2 b70) b5
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b82 : ¬ v 82 := u4x2 h.g38.c7097 b5 (neg2 b75) (neg2 b89)
  have b91 : v 91 := u4x3 h.g37.c7027 (neg2 b68) b32 b39
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u5x0 h.g47.c8345 b49 b35 b82 (neg2 b91)
  have b61 : ¬ v 61 := u4x3 h.g19.c3498 (neg2 b91) b35 b56
  exact u4x4 h.g25.c4278 (neg2 b77) b49 b54 b61

theorem d9771 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 6 ∨ v 43 ∨ ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u4x0 h.g6.c711 b7 b5 b6
  have b84 : ¬ v 84 := u4x0 h.g7.c900 b7 b5 b6
  exact u4x4 h.g31.c5115 (neg2 b70) b43 b77 b84

theorem d9772 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 35 ∨ v 49 ∨ v 43 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d9773 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u4x0 (d9767 v h) b6 (neg2 b4) (neg2 b1)
  have b7 : v 7 := u5x0 (d9771 v h) b6 b43 (neg2 b70) b5
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u5x5 (d9770 v h) b36 b39 b6 (neg2 b4) (neg2 b1)

theorem d9774 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b6 : v 6 := u3x0 (d9773 v h) (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4031 b43 b48 (neg2 b70)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x3 h.g31.c5139 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b90 : v 90 := u4x3 h.g37.c6847 (neg2 b62) b39 b76
  have b89 : v 89 := u5x4 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  have b49 : v 49 := u5x4 h.g47.c8178 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  have b42 : v 42 := u5x4 h.g22.c3957 (neg2 b90) b41 b56 (neg2 b62)
  have b40 : v 40 := u4x1 h.g40.c7334 (neg2 b62) b76 (neg2 b89)
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d9775 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b6 : v 6 := u3x0 (d9773 v h) (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4031 b43 b48 (neg2 b70)
  have b5 : ¬ v 5 := u3x0 (d9659 v h) (neg2 b4) (neg2 b1)
  have b29 : v 29 := u4x0 (d9774 v h) b7 (neg2 b4) (neg2 b1)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b90 : v 90 := u5x4 h.g37.c6859 (neg2 b62) b39 b32 b83
  have b71 : ¬ v 71 := u5x2 h.g29.c4908 (neg2 b62) b36 b83 b43
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b35 : v 35 := u4x3 h.g18.c3474 (neg2 b90) b34 b56
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b89 : v 89 := u5x4 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  exact u4x4 h.g40.c7319 (neg2 b61) b33 b83 (neg2 b89)

theorem d9776 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b7 : v 7 := u3x0 (d9775 v h) (neg2 b4) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b6 : v 6 := u3x0 (d9773 v h) (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b36 : v 36 := u4x3 h.g31.c5139 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b39 : ¬ v 39 := u4x3 h.g0.c87 (neg2 b1) (neg2 b36) (neg2 b4)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  exact u4x4 h.g20.c3618 b39 (neg2 b55) b41 b42

theorem d9777 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u3x0 (d9744 v h) (neg2 b4) (neg2 b1)
  have b46 : v 46 := u3x0 (d9765 v h) (neg2 b4) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c108 (neg2 b1) (neg2 b4) (neg2 b46)
  have b6 : v 6 := u3x0 (d9773 v h) (neg2 b4) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b7 : v 7 := u3x0 (d9775 v h) (neg2 b4) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b29 : v 29 := u3x0 (d9776 v h) (neg2 b4) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d9778 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 36 ∨ v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : ¬ v 64 := u5x0 h.g37.c6903 b4 b77 b39 b46
  have b69 : ¬ v 69 := u4x0 h.g38.c7038 b39 b77 b46
  have b62 : ¬ v 62 := u4x2 h.g19.c3523 b36 b50 b64
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b76 : v 76 := u5x2 h.g36.c6714 (neg2 b57) b4 b39 b46
  have b54 : v 54 := u5x2 h.g5.c663 (neg2 b76) b6 (neg2 b57) b7
  have b85 : ¬ v 85 := u4x3 h.g28.c4706 (neg2 b54) b29 b36
  have b78 : ¬ v 78 := u5x0 h.g16.c3151 b29 (neg2 b54) b62 b69
  exact u4x4 h.g42.c7579 b6 (neg2 b76) b78 b85

theorem d9779 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 36 ∨ v 46 ∨ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b77 : v 77 := u8x0 (d9778 v h) b36 b46 b39 b29 b7 b6 b4
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b32 : v 32 := u4x1 h.g35.c6462 b4 b39 b46
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b81 : ¬ v 81 := u5x0 h.g6.c801 b4 b55 b6 b7
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b26 : v 26 := u4x0 h.g39.c7167 b74 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b75 : v 75 := u5x2 h.g36.c6686 (neg2 b56) b46 b39 (neg2 b88)
  have b63 : ¬ v 63 := u5x0 h.g40.c7364 b47 (neg2 b75) b83 (neg2 b89)
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  have b25 : v 25 := u5x1 h.g14.c2935 (neg2 b88) (neg2 b53) b63 b70
  exact u4x4 h.g2.c331 (neg2 b25) (neg2 b32) (neg2 b26) (neg2 b33)

theorem d9780 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 78 ∨ ¬ v 42 ∨ ¬ v 54 ∨ v 36 ∨ ¬ v 71 ∨ v 29 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u5x4 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b62
  have b35 : v 35 := u5x4 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62
  have b61 : v 61 := u5x3 h.g20.c3638 (neg2 b71) b36 (neg2 b55) (neg2 b69)
  have b41 : v 41 := u5x3 h.g20.c3644 (neg2 b71) b36 (neg2 b55) (neg2 b69)
  have b40 : v 40 := u4x1 h.g41.c7533 (neg2 b69) (neg2 b75) b47
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  exact u5x5 h.g18.c3487 (neg2 b90) b34 b33 (neg2 b61) b70

theorem d9781 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 46 ∨ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b77 : v 77 := u8x0 (d9778 v h) b36 b46 b39 b29 b7 b6 b4
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b85 : ¬ v 85 := u4x3 h.g28.c4706 (neg2 b54) b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b55 : v 55 := u10x0 (d9779 v h) b36 b46 b39 b29 b47 b7 b6 b70 (neg2 b1)
  have b75 : v 75 := u4x2 h.g36.c6660 (neg2 b55) b39 b46
  have b62 : v 62 := u11x0 (d9780 v h) (neg2 b75) (neg2 b55) (neg2 b78) (neg2 b42) (neg2 b54) b36 (neg2 b71) b29 b47 b70
  have b76 : v 76 := u4x2 h.g37.c6849 (neg2 b62) b39 b46
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  exact u5x5 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84 (neg2 b90)

theorem d9782 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 22 ∨ ¬ v 71 ∨ v 46 ∨ v 29 ∨ v 47 ∨ v 50 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b60 : ¬ v 60 := u4x2 h.g12.c2398 b22 (neg2 b53) b64
  have b67 : ¬ v 67 := u5x4 h.g12.c2477 (neg2 b71) b22 (neg2 b53) b61
  exact u4x4 h.g23.c4105 b46 b47 b60 b67

theorem d9783 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 77 ∨ v 22 ∨ v 40 ∨ ¬ v 36 ∨ v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u5x0 h.g6.c801 b4 b55 b6 b7
  have b88 : v 88 := u4x3 h.g27.c4564 b22 b29 b81
  have b85 : ¬ v 85 := u4x3 h.g27.c4565 b22 b29 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b62 : ¬ v 62 := u5x3 h.g22.c3919 (neg2 b88) b39 b40 b70
  have b41 : v 41 := u5x3 h.g22.c3922 (neg2 b88) b39 b40 b70
  have b63 : v 63 := u5x3 h.g22.c3916 (neg2 b88) b39 b40 b70
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b68 : ¬ v 68 := u5x4 h.g16.c3143 (neg2 b78) b29 b55 b62
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  have b76 : v 76 := u4x2 h.g37.c6876 (neg2 b63) b46 b39
  exact u5x5 h.g25.c4261 (neg2 b76) b48 (neg2 b56) (neg2 b63) b68

theorem d9784 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b36 : v 36 := u9x0 (d9781 v h) b46 b39 b29 b47 b7 b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b64 : v 64 := u8x0 (d9782 v h) b22 (neg2 b71) b46 b29 b47 b50 (neg2 b53)
  have b77 : v 77 := u5x2 h.g37.c6903 (neg2 b64) b4 b39 b46
  have b54 : v 54 := u5x2 h.g5.c692 (neg2 b77) b7 b6 (neg2 b64)
  have b55 : v 55 := u13x0 (d9783 v h) (neg2 b77) b22 b40 (neg2 b36) b46 b39 b29 b7 (neg2 b43) b6 b70 b4
  have b75 : v 75 := u4x2 h.g36.c6660 (neg2 b55) b39 b46
  have b62 : ¬ v 62 := u4x0 h.g40.c7344 b40 (neg2 b75) b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7533 b40 (neg2 b75) b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7371 b47 (neg2 b75) b40
  have b78 : ¬ v 78 := u5x0 h.g13.c2665 b22 (neg2 b53) b62 b69
  have b85 : ¬ v 85 := u5x0 h.g17.c3340 b29 (neg2 b54) b63 b70
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d9785 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 32 ∨ v 62 ∨ v 55 ∨ v 36 ∨ ¬ v 46 ∨ v 29 ∨ v 50 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b34 : v 34 := u4x2 h.g15.c3042 b29 b50 b35
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b48 : ¬ v 48 := u4x3 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34)
  have b91 : ¬ v 91 := u5x4 h.g48.c8372 (neg2 b57) b7 b35 b83
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  exact u9x9 (d9059 v h) b29 b48 b69 b84 b55 b6 b62 b36 (neg2 b85)

theorem d9786 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 81 ∨ v 77 ∨ v 36 ∨ v 39 ∨ v 29 ∨ v 47 ∨ v 50 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u4x3 h.g31.c5111 (neg2 b69) b36 b29
  have b88 : ¬ v 88 := u4x3 h.g38.c7037 (neg2 b69) b39 b77
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b26 : v 26 := u4x0 h.g39.c7165 b74 b81 b88
  have b27 : v 27 := u4x0 h.g42.c7651 b74 b81 b88
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d9787 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 49 ∨ ¬ v 32 ∨ v 78 ∨ v 55 ∨ v 77 ∨ ¬ v 46 ∨ v 29 ∨ v 50 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b57 : ¬ v 57 := u5x0 h.g48.c8355 b7 b76 b83 b49
  have b48 : ¬ v 48 := u4x3 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34)
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  exact u5x5 h.g44.c7869 (neg2 b64) b6 b77 b84 b48

theorem d9788 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 62 ∨ v 69 ∨ v 55 ∨ v 77 ∨ v 36 ∨ ¬ v 46 ∨ v 29 ∨ v 50 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b35 : v 35 := u10x0 (d9785 v h) (neg2 b32) b62 b55 b36 (neg2 b46) b29 b50 b7 b6
  have b49 : ¬ v 49 := u4x3 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35)
  have b85 : v 85 := u11x0 (d9787 v h) b49 (neg2 b32) b78 b55 b77 (neg2 b46) b29 b50 b7 b6
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  exact u10x10 (d9067 v h) b29 b61 b49 b7 b69 b84 b55 b62 b36 (neg2 b85)

theorem d9789 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 81 ∨ v 36 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4571 b29 b36 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c612 b4 b54 b6 b7
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u4x4 h.g39.c7167 b26 b74 b81 b47

theorem d9790 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 77 ∨ v 36 ∨ ¬ v 46 ∨ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b81 : ¬ v 81 := u5x0 h.g6.c801 b4 b55 b6 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b69 : ¬ v 69 := u9x0 (d9786 v h) b81 b77 b36 b39 b29 b47 b50 b4
  have b85 : ¬ v 85 := u8x0 (d9789 v h) b81 b36 b29 b47 b7 b6 (neg2 b1)
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  have b62 : v 62 := u11x1 (d9788 v h) (neg2 b32) b69 b55 b77 b36 (neg2 b46) b29 b50 b7 b6
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  exact u5x5 h.g44.c7868 (neg2 b64) b6 b77 b84 (neg2 b90)

theorem d9792 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 62 ∨ v 74 ∨ ¬ v 46 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x2 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b46)
  have b81 : v 81 := u4x2 h.g39.c7167 b26 b74 b47
  exact u5x5 h.g13.c2755 (neg2 b81) b25 b26 b62 b69

theorem d9793 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 55 ∨ v 77 ∨ v 36 ∨ v 39 ∨ v 29 ∨ ¬ v 5 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b88 : ¬ v 88 := u4x3 h.g38.c7037 (neg2 b69) b39 b77
  have b60 : v 60 := u4x2 h.g20.c3611 b39 (neg2 b55) (neg2 b69)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b26 : v 26 := u4x1 h.g14.c2974 (neg2 b89) (neg2 b60) b70
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9794 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 69 ∨ v 74 ∨ ¬ v 32 ∨ v 85 ∨ v 77 ∨ ¬ v 46 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b78 : ¬ v 78 := u9x1 (d9792 v h) b69 b62 b74 (neg2 b46) (neg2 b5) (neg2 b53) (neg2 b43) (neg2 b1)
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b49 : ¬ v 49 := u4x3 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34)
  have b84 : ¬ v 84 := u5x0 h.g26.c4489 b49 b47 b48 b69
  have b83 : ¬ v 83 := u5x0 h.g26.c4458 b48 b47 b62 b49
  have b64 : ¬ v 64 := u5x0 h.g44.c7869 b6 b77 b84 b48
  have b57 : ¬ v 57 := u5x0 h.g48.c8355 b7 b76 b83 b49
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d9795 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 36 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : v 46 := u8x0 (d9784 v h) b39 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b55 : v 55 := u10x0 (d9790 v h) b77 b36 (neg2 b46) b39 b29 b47 b7 b6 (neg2 b1)
  have b85 : ¬ v 85 := u4x3 h.g28.c4733 (neg2 b55) b36 b29
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b69 : ¬ v 69 := u9x0 (d9793 v h) (neg2 b55) b77 b36 b39 b29 (neg2 b5) b70 (neg2 b1)
  have b62 : v 62 := u12x0 (d9794 v h) b69 b74 (neg2 b32) b85 b77 (neg2 b46) b29 b7 (neg2 b43) b6 (neg2 b1)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b88 : ¬ v 88 := u5x0 h.g22.c3910 b39 (neg2 b55) (neg2 b62) b70
  have b41 : v 41 := u5x1 h.g22.c3964 (neg2 b90) (neg2 b55) (neg2 b62) b70
  have b27 : v 27 := u4x1 h.g15.c2995 (neg2 b90) (neg2 b53) b70
  have b84 : v 84 := u5x3 h.g44.c7868 (neg2 b64) b6 b77 (neg2 b90)
  have b28 : v 28 := u4x0 h.g46.c8140 b74 (neg2 b84) b88
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d9796 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 22 ∨ v 74 ∨ ¬ v 71 ∨ ¬ v 78 ∨ ¬ v 42 ∨ ¬ v 54 ∨ v 36 ∨ ¬ v 46 ∨ v 29 ∨ v 50 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : v 69 := u9x0 (d9792 v h) (neg2 b78) b62 b74 (neg2 b46) (neg2 b5) (neg2 b53) (neg2 b43) (neg2 b1)
  have b68 : ¬ v 68 := u5x4 h.g16.c3152 (neg2 b78) b29 (neg2 b54) b62
  have b28 : v 28 := u5x4 h.g13.c2667 (neg2 b78) b22 (neg2 b53) b62
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b27 : v 27 := u5x3 h.g12.c2482 (neg2 b71) b22 (neg2 b53) b68
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d9797 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 78 ∨ ¬ v 42 ∨ v 84 ∨ ¬ v 54 ∨ v 36 ∨ ¬ v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b85 : ¬ v 85 := u4x3 h.g28.c4706 (neg2 b54) b29 b36
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b71 : v 71 := u4x1 h.g34.c6442 b4 b39 b85
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b62 : v 62 := u15x0 (d9796 v h) b22 b74 (neg2 b71) (neg2 b78) (neg2 b42) (neg2 b54) b36 (neg2 b46) b29 b50 (neg2 b5) (neg2 b53) (neg2 b43) (neg2 b1)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b76 : v 76 := u4x2 h.g37.c6848 (neg2 b62) b39 (neg2 b88)
  exact u5x5 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84 (neg2 b90)

theorem d9798 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u8x0 (d9784 v h) b39 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b77 : v 77 := u9x0 (d9795 v h) b36 b39 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b85 : ¬ v 85 := u4x3 h.g28.c4706 (neg2 b54) b29 b36
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b22 : v 22 := u13x0 (d9797 v h) (neg2 b78) (neg2 b42) b84 (neg2 b54) b36 (neg2 b46) b39 b29 b7 (neg2 b43) b6 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b81 : v 81 := u4x2 h.g39.c7167 b26 b74 b47
  have b63 : v 63 := u5x3 h.g14.c2962 (neg2 b89) b26 (neg2 b53) b70
  have b60 : ¬ v 60 := u5x3 h.g14.c2965 (neg2 b89) b26 (neg2 b53) b70
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b49 : v 49 := u4x1 h.g25.c4299 (neg2 b77) b47 (neg2 b63)
  have b69 : ¬ v 69 := u4x3 h.g20.c3611 b39 (neg2 b55) b60
  have b67 : v 67 := u4x3 h.g20.c3610 b39 (neg2 b55) b60
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  have b61 : ¬ v 61 := u5x3 h.g16.c3154 (neg2 b78) b29 (neg2 b54) b69
  exact u5x5 h.g13.c2639 (neg2 b77) b28 (neg2 b53) b61 (neg2 b67)

theorem d9799 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 62 ∨ v 69 ∨ v 77 ∨ ¬ v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  exact u12x12 (d9794 v h) b62 b69 b74 (neg2 b32) b85 b77 (neg2 b46) b29 b7 (neg2 b43) b6 (neg2 b1)

theorem d9800 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 77 ∨ v 40 ∨ ¬ v 46 ∨ v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b85 : v 85 := u11x0 (d9799 v h) b62 b69 b77 (neg2 b46) b39 b29 b7 (neg2 b43) b6 (neg2 b1)
  have b22 : v 22 := u5x1 h.g28.c4673 (neg2 b53) b29 b82 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u7x7 (d9653 v h) b54 b7 b26 b47 b40 b39 b6

theorem d9801 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 40 ∨ ¬ v 36 ∨ ¬ v 46 ∨ v 39 ∨ v 47 ∨ ¬ v 53 ∨ ¬ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u4x3 h.g20.c3624 b39 b40 (neg2 b62)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b67 : v 67 := u4x3 h.g20.c3622 b39 b40 (neg2 b62)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b48 : v 48 := u4x1 h.g25.c4275 (neg2 b76) b47 b49
  have b25 : v 25 := u5x1 h.g35.c6604 (neg2 b53) b75 b39 b89
  have b27 : v 27 := u4x1 h.g13.c2618 (neg2 b76) (neg2 b53) (neg2 b67)
  exact u4x4 h.g3.c374 (neg2 b25) (neg2 b46) (neg2 b27) (neg2 b48)

theorem d9802 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 62 ∨ v 40 ∨ ¬ v 36 ∨ v 29 ∨ v 47 ∨ v 7 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b69 : v 69 := u5x4 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b62
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d9803 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b46 : v 46 := u8x0 (d9784 v h) b39 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b36 : v 36 := u8x0 (d9798 v h) b39 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b62 : ¬ v 62 := u9x0 (d9801 v h) b40 (neg2 b36) (neg2 b46) b39 b47 (neg2 b53) (neg2 b43) b70
  have b77 : v 77 := u10x1 (d9800 v h) b62 b40 (neg2 b46) b39 b29 b7 (neg2 b43) b6 (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b85 : v 85 := u10x0 (d9802 v h) (neg2 b54) (neg2 b77) b62 b40 (neg2 b36) b29 b47 b7 (neg2 b43)
  have b78 : ¬ v 78 := u4x2 h.g28.c4703 (neg2 b54) b29 (neg2 b85)
  have b61 : ¬ v 61 := u5x3 h.g17.c3343 (neg2 b85) b29 (neg2 b54) b70
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  have b42 : v 42 := u4x1 h.g21.c3810 (neg2 b77) b40 b61
  exact u4x4 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42) (neg2 b49)

theorem d9804 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 62 ∨ v 46 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b81 : ¬ v 81 := u5x0 h.g26.c4402 b46 b47 b62 b69
  have b54 : ¬ v 54 := u5x2 h.g16.c3151 (neg2 b78) b29 b62 b69
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b74 : ¬ v 74 := u5x0 h.g5.c612 b4 b54 b6 b7
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u4x4 h.g39.c7167 b26 b74 b81 b47

theorem d9805 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 57 ∨ ¬ v 41 ∨ v 77 ∨ v 46 ∨ ¬ v 39 ∨ v 29 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b32 : v 32 := u5x2 h.g36.c6726 (neg2 b57) b4 b83 b46
  have b64 : ¬ v 64 := u5x0 h.g37.c6897 b4 b77 b84 b46
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d9806 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 91 ∨ v 46 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u5x0 h.g5.c612 b4 b54 b6 b7
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b81 : ¬ v 81 := u5x3 h.g36.c6711 (neg2 b57) b4 b76 b46
  have b42 : v 42 := u5x3 h.g48.c8360 (neg2 b57) b7 b76 (neg2 b91)
  have b26 : v 26 := u4x0 h.g39.c7166 b74 b81 (neg2 b89)
  have b28 : v 28 := u4x0 h.g46.c8138 b74 b81 (neg2 b91)
  exact u4x4 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28) (neg2 b42)

theorem d9807 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 35 ∨ ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  exact u4x4 h.g18.c3463 (neg2 b89) b33 b34 b70

theorem d9808 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 85 ∨ v 62 ∨ v 77 ∨ v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b69 : v 69 := u9x0 (d9804 v h) (neg2 b78) b62 b46 b29 b47 b7 b6 (neg2 b1)
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b55 : v 55 := u10x0 (d9805 v h) (neg2 b57) (neg2 b41) b77 b46 (neg2 b39) b29 b7 b6 b4
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b54 : v 54 := u9x0 (d9806 v h) (neg2 b89) (neg2 b40) (neg2 b57) (neg2 b91) b46 b7 b6 b4
  have b35 : v 35 := u5x4 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62
  have b42 : ¬ v 42 := u6x0 (d9807 v h) (neg2 b35) (neg2 b89) (neg2 b40) (neg2 b41) b70
  have b76 : v 76 := u5x2 h.g48.c8360 (neg2 b57) b7 b42 (neg2 b91)
  have b63 : v 63 := u4x3 h.g22.c3990 (neg2 b91) b42 (neg2 b55)
  have b75 : v 75 := u4x2 h.g47.c8306 (neg2 b55) b42 (neg2 b91)
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  exact u4x4 h.g40.c7365 (neg2 b63) b47 (neg2 b75) b83

theorem d9809 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 62 ∨ v 77 ∨ v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b78 : ¬ v 78 := u13x0 (d9808 v h) b85 b62 b77 b46 b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b42 : ¬ v 42 := u4x3 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b35)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  exact u4x4 h.g19.c3528 b36 b50 b41 b42

theorem d9810 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 36 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b81 : v 81 := u8x1 (d9789 v h) (neg2 b85) b36 b29 b47 b7 b6 (neg2 b1)
  exact u5x5 h.g6.c801 (neg2 b81) b4 b55 b6 b7

theorem d9811 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b77 : v 77 := u12x2 (d9809 v h) b85 b62 b46 b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b69 : v 69 := u5x4 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b62
  have b35 : v 35 := u5x4 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b83 : v 83 := u5x3 h.g36.c6726 (neg2 b57) b4 b32 b46
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  exact u4x4 h.g42.c7591 b6 b34 (neg2 b83) b85

theorem d9812 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 62 ∨ v 85 ∨ v 36 ∨ v 29 ∨ v 50 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b84 : v 84 := u5x3 h.g44.c7868 (neg2 b64) b6 b77 (neg2 b90)
  have b41 : v 41 := u5x3 h.g44.c7874 (neg2 b64) b6 b77 (neg2 b90)
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b35 : v 35 := u4x1 h.g46.c8077 b7 (neg2 b84) b85
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b68 : v 68 := u5x4 h.g20.c3640 (neg2 b71) b36 (neg2 b55) (neg2 b62)
  exact u4x4 h.g15.c3041 b29 b50 b34 (neg2 b68)

theorem d9813 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b62 : v 62 := u10x0 (d9811 v h) b46 b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b77 : v 77 := u8x0 (d9812 v h) (neg2 b62) b85 b36 b29 b50 b7 b6
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b34 : v 34 := u4x1 h.g18.c3481 (neg2 b90) (neg2 b54) b70
  have b61 : ¬ v 61 := u5x3 h.g16.c3154 (neg2 b78) b29 (neg2 b54) b69
  have b32 : v 32 := u5x2 h.g37.c6915 (neg2 b64) b4 b84 b46
  have b40 : v 40 := u4x1 h.g22.c3946 (neg2 b89) (neg2 b62) b70
  have b28 : v 28 := u4x1 h.g13.c2640 (neg2 b77) (neg2 b53) b61
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  exact u7x7 (d9600 v h) b55 b7 b47 b46 b26 b33 b6

theorem d9814 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 78 ∨ v 77 ∨ v 62 ∨ ¬ v 46 ∨ v 36 ∨ ¬ v 39 ∨ v 29 ∨ v 47 ∨ v 50 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b69 : v 69 := u5x4 h.g16.c3142 (neg2 b78) b29 b55 b62
  have b68 : ¬ v 68 := u5x4 h.g16.c3143 (neg2 b78) b29 b55 b62
  have b91 : v 91 := u5x4 h.g31.c5086 (neg2 b69) b36 b77 b84
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b76 : v 76 := u5x2 h.g48.c8354 (neg2 b57) b7 b83 (neg2 b91)
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d9815 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 62 ∨ ¬ v 46 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b74 : v 74 := u9x3 (d9792 v h) b69 (neg2 b78) b62 (neg2 b46) (neg2 b5) (neg2 b53) (neg2 b43) (neg2 b1)
  have b54 : ¬ v 54 := u5x2 h.g16.c3151 (neg2 b78) b29 b62 b69
  exact u5x5 h.g5.c612 (neg2 b74) b4 b54 b6 b7

theorem d9816 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 62 ∨ ¬ v 46 ∨ ¬ v 39 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b35 : ¬ v 35 := u6x1 (d9807 v h) (neg2 b42) (neg2 b89) (neg2 b40) (neg2 b41) b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  exact u5x5 h.g47.c8345 (neg2 b56) b49 b35 b82 (neg2 b91)

theorem d9817 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 77 ∨ v 62 ∨ v 36 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b39 : v 39 := u7x0 (d9803 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b46 : v 46 := u9x0 (d9813 v h) b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b55 : v 55 := u12x0 (d9814 v h) (neg2 b78) b77 b62 (neg2 b46) b36 (neg2 b39) b29 b47 b50 b7 b6
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b69 : v 69 := u9x0 (d9815 v h) (neg2 b78) b62 (neg2 b46) b29 b7 (neg2 b43) b6 (neg2 b1)
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b42 : ¬ v 42 := u11x0 (d9816 v h) (neg2 b56) (neg2 b40) (neg2 b41) (neg2 b91) (neg2 b89) b62 (neg2 b46) (neg2 b39) b47 b70
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  have b63 : v 63 := u4x3 h.g22.c3990 (neg2 b91) b42 (neg2 b55)
  have b76 : v 76 := u5x2 h.g48.c8360 (neg2 b57) b7 b42 (neg2 b91)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  exact u5x5 h.g25.c4261 (neg2 b76) b48 (neg2 b56) (neg2 b63) b68

theorem d9818 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 36 ∨ ¬ v 39 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b34 : v 34 := u4x1 h.g42.c7588 b6 b78 b85
  have b42 : ¬ v 42 := u4x3 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b35)
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  exact u4x4 h.g19.c3528 b36 b50 b41 b42

theorem d9819 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 36 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b39 : v 39 := u7x0 (d9803 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b46 : v 46 := u9x0 (d9813 v h) b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b69 : v 69 := u9x0 (d9815 v h) (neg2 b78) b62 (neg2 b46) b29 b7 (neg2 b43) b6 (neg2 b1)
  have b77 : v 77 := u10x1 (d9817 v h) (neg2 b78) b62 b36 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  exact u4x4 h.g25.c4302 (neg2 b77) b49 b47 b48

theorem d9820 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u7x0 (d9803 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b46 : v 46 := u9x0 (d9813 v h) b36 (neg2 b39) b29 b47 b7 b6 b70 (neg2 b1)
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b62 : v 62 := u8x0 (d9819 v h) b36 b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b77 : v 77 := u8x0 (d9812 v h) (neg2 b62) b85 b36 b29 b50 b7 b6
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  exact u5x5 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61) b69

theorem d9821 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 62 ∨ v 46 ∨ v 40 ∨ v 29 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b81 : ¬ v 81 := u5x0 h.g26.c4402 b46 b47 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b78 : ¬ v 78 := u9x1 (d9804 v h) b69 b62 b46 b29 b47 b7 b6 (neg2 b1)
  have b74 : ¬ v 74 := u4x1 h.g34.c6447 b4 b78 b46
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b88 : v 88 := u4x3 h.g27.c4564 b22 b29 b81
  have b89 : v 89 := u5x4 h.g28.c4672 (neg2 b53) b22 b29 b82
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b75 : v 75 := u5x2 h.g36.c6680 (neg2 b56) b46 b82 (neg2 b88)
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  exact u4x4 h.g40.c7371 (neg2 b63) b47 (neg2 b75) b40

theorem d9822 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u7x0 (d9803 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9820 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b69 : v 69 := u10x0 (d9821 v h) b62 b46 b40 b29 b47 b7 b6 b70 (neg2 b1)
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b85 : v 85 := u10x0 (d9802 v h) (neg2 b54) (neg2 b77) b62 b40 (neg2 b36) b29 b47 b7 (neg2 b43)
  have b78 : ¬ v 78 := u4x2 h.g28.c4703 (neg2 b54) b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b34 : v 34 := u5x3 h.g17.c3346 (neg2 b85) b29 (neg2 b54) b70
  have b61 : ¬ v 61 := u5x3 h.g17.c3343 (neg2 b85) b29 (neg2 b54) b70
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  exact u5x5 h.g21.c3782 (neg2 b76) b41 b40 b61 (neg2 b69)

theorem d9823 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b39 : v 39 := u7x0 (d9803 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9820 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b62 : v 62 := u7x0 (d9822 v h) b29 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b74 : ¬ v 74 := u4x1 h.g34.c6447 b4 b78 b46
  have b48 : v 48 := u4x3 h.g42.c7581 b6 (neg2 b76) b78
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u5x3 h.g17.c3346 (neg2 b85) b29 (neg2 b54) b70
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  exact u5x5 h.g43.c7765 (neg2 b53) b27 b75 b41 b89

theorem d9824 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 62 ∨ v 46 ∨ v 36 ∨ v 39 ∨ v 33 ∨ v 47 ∨ v 50 ∨ ¬ v 5 ∨ ¬ v 53 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b64 : ¬ v 64 := u5x0 h.g37.c6903 b4 b77 b39 b46
  have b69 : ¬ v 69 := u4x0 h.g38.c7038 b39 b77 b46
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  have b81 : ¬ v 81 := u5x0 h.g26.c4402 b46 b47 b62 b69
  have b76 : v 76 := u5x2 h.g36.c6714 (neg2 b57) b4 b39 b46
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b85 : ¬ v 85 := u4x3 h.g27.c4553 b22 b74 b36
  have b78 : ¬ v 78 := u5x0 h.g13.c2665 b22 (neg2 b53) b62 b69
  exact u4x4 h.g42.c7579 b6 (neg2 b76) b78 b85

theorem d9825 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 62 ∨ v 46 ∨ v 33 ∨ v 47 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u5x0 h.g26.c4402 b46 b47 b62 b69
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9826 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 62 ∨ v 46 ∨ v 36 ∨ v 39 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b77 : v 77 := u12x0 (d9824 v h) b62 b46 b36 b39 b33 b47 b50 (neg2 b5) (neg2 b53) b6 (neg2 b1)
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b69 : v 69 := u9x0 (d9825 v h) (neg2 b78) b62 b46 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)
  have b91 : v 91 := u5x4 h.g31.c5098 (neg2 b69) b36 (neg2 b71) (neg2 b78)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b85 : ¬ v 85 := u4x3 h.g31.c5102 (neg2 b69) b36 (neg2 b71)
  have b76 : v 76 := u5x2 h.g36.c6714 (neg2 b57) b4 b39 b46
  have b83 : v 83 := u5x3 h.g48.c8363 (neg2 b57) b7 (neg2 b77) (neg2 b91)
  exact u4x4 h.g42.c7582 b6 (neg2 b76) (neg2 b83) b85

theorem d9827 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 71 ∨ v 46 ∨ v 36 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b22 : v 22 := u5x1 h.g28.c4670 (neg2 b53) (neg2 b71) b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u7x7 (d9600 v h) b55 b7 b47 b46 b26 b33 b6

theorem d9828 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 46 ∨ v 36 ∨ v 39 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b85 : ¬ v 85 := u9x0 (d9827 v h) (neg2 b71) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b77 : v 77 := u12x0 (d9824 v h) b62 b46 b36 b39 b33 b47 b50 (neg2 b5) (neg2 b53) b6 (neg2 b1)
  have b78 : ¬ v 78 := u10x0 (d9826 v h) b62 b46 b36 b39 b33 b47 b7 b6 (neg2 b1)
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d9829 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 36 ∨ v 39 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b85 : ¬ v 85 := u9x0 (d9827 v h) (neg2 b71) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b62 : v 62 := u9x0 (d9828 v h) b46 b36 b39 b33 b47 b7 b6 (neg2 b1)
  have b76 : v 76 := u4x2 h.g37.c6849 (neg2 b62) b39 b46
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b77 : v 77 := u5x2 h.g37.c6903 (neg2 b64) b4 b39 b46
  have b84 : v 84 := u5x3 h.g44.c7877 (neg2 b64) b6 (neg2 b76) (neg2 b90)
  exact u4x4 h.g45.c8068 b7 (neg2 b77) (neg2 b84) b85

theorem d9830 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 62 ∨ ¬ v 85 ∨ v 88 ∨ v 32 ∨ v 36 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b67 : ¬ v 67 := u5x0 h.g30.c5039 b22 b77 b36 (neg2 b85)
  have b60 : ¬ v 60 := u5x3 h.g14.c2857 (neg2 b85) b22 (neg2 b53) b70
  have b54 : v 54 := u5x2 h.g5.c612 (neg2 b74) b4 b6 b7
  exact u4x4 h.g16.c3124 b32 (neg2 b54) b60 b67

theorem d9831 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 85 ∨ v 32 ∨ v 36 ∨ v 39 ∨ v 33 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : v 89 := u4x3 h.g36.c6649 (neg2 b54) b32 b39
  have b34 : v 34 := u4x2 h.g18.c3463 (neg2 b89) b33 b70
  have b63 : v 63 := u5x3 h.g18.c3448 (neg2 b89) b33 (neg2 b54) b70
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b71 : ¬ v 71 := u5x2 (d8595 v h) b36 b6 (neg2 b83) (neg2 b85)
  exact u4x4 h.g42.c7575 b6 b71 (neg2 b83) b48

theorem d9832 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 39 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b46 : v 46 := u8x0 (d9829 v h) b36 b39 b33 b47 b7 b6 (neg2 b1)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b88 : ¬ v 88 := u4x3 h.g35.c6461 b4 b32 b39
  have b85 : v 85 := u4x3 h.g35.c6460 b4 b32 b39
  have b54 : ¬ v 54 := u11x0 (d9831 v h) (neg2 b85) b32 b36 b39 b33 (neg2 b29) b47 (neg2 b43) b6 b70
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b62 : ¬ v 62 := u4x0 h.g29.c4904 b36 b76 (neg2 b85)
  exact u12x12 (d9830 v h) b77 b62 (neg2 b85) b88 b32 b36 b33 b47 b7 b6 b70 (neg2 b1)

theorem d9833 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 33 ∨ v 47 ∨ ¬ v 5 ∨ ¬ v 53 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  exact u5x5 h.g28.c4654 (neg2 b53) b22 b75 b82 b89

theorem d9834 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 91 ∨ ¬ v 57 ∨ v 85 ∨ v 46 ∨ v 36 ∨ ¬ v 40 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b89 : ¬ v 89 := u9x1 (d9806 v h) b54 (neg2 b40) (neg2 b57) (neg2 b91) b46 b7 b6 b4
  have b83 : v 83 := u5x3 h.g36.c6708 (neg2 b57) b4 b76 b46
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  exact u4x4 h.g28.c4723 (neg2 b55) b36 (neg2 b71) b89

theorem d9835 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 54 ∨ ¬ v 91 ∨ ¬ v 69 ∨ v 85 ∨ v 46 ∨ v 36 ∨ v 33 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b83 : v 83 := u5x3 h.g36.c6708 (neg2 b57) b4 b76 b46
  have b42 : v 42 := u5x3 h.g48.c8360 (neg2 b57) b7 b76 (neg2 b91)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b34 : v 34 := u4x1 h.g42.c7591 b6 (neg2 b83) b85
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b61 : v 61 := u5x3 h.g20.c3638 (neg2 b71) b36 (neg2 b55) (neg2 b69)
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  exact u5x5 h.g18.c3453 (neg2 b89) b33 (neg2 b54) (neg2 b61) b35

theorem d9836 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 77 ∨ v 46 ∨ v 62 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b69 : v 69 := u9x0 (d9825 v h) (neg2 b78) b62 b46 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b91 : v 91 := u5x4 h.g31.c5089 (neg2 b69) b36 b77 (neg2 b78)
  have b54 : v 54 := u10x0 (d9834 v h) (neg2 b91) (neg2 b57) b85 b46 b36 (neg2 b40) b7 b6 b4
  have b76 : v 76 := u11x0 (d9835 v h) (neg2 b54) (neg2 b91) (neg2 b69) b85 b46 b36 b33 b7 b6 b4
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b32 : v 32 := u5x2 h.g36.c6726 (neg2 b57) b4 b83 b46
  have b35 : v 35 := u5x2 h.g48.c8372 (neg2 b57) b7 b83 (neg2 b91)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  exact u4x4 h.g26.c4431 (neg2 b82) b47 b62 b49

theorem d9837 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 46 ∨ v 62 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b85 : v 85 := u9x0 (d9836 v h) b77 b46 b62 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b71 : ¬ v 71 := u9x1 (d9827 v h) (neg2 b85) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6438 b4 b71 b46
  exact u9x9 (d9825 v h) b69 (neg2 b78) b62 b46 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)

theorem d9838 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 69 ∨ v 84 ∨ v 85 ∨ ¬ v 54 ∨ v 46 ∨ v 36 ∨ v 33 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b83 : v 83 := u5x3 h.g36.c6708 (neg2 b57) b4 b76 b46
  have b91 : ¬ v 91 := u11x2 (d9835 v h) b76 (neg2 b54) (neg2 b69) b85 b46 b36 b33 b7 b6 b4
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  exact u5x5 h.g31.c5095 (neg2 b69) b36 (neg2 b71) b84 b91

theorem d9839 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 77 ∨ v 46 ∨ v 62 ∨ ¬ v 39 ∨ v 36 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b69 : v 69 := u9x0 (d9825 v h) (neg2 b78) b62 b46 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b76 : v 76 := u11x0 (d9838 v h) (neg2 b69) b84 b85 (neg2 b54) b46 b36 b33 b7 b6 b4
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b48 : v 48 := u4x1 h.g25.c4273 (neg2 b76) b47 b68
  have b49 : v 49 := u5x4 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b83
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d9840 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 62 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b77 : v 77 := u8x0 (d9837 v h) b46 b62 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b85 : v 85 := u11x0 (d9839 v h) (neg2 b77) b46 b62 (neg2 b39) b36 b33 b47 b7 b6 (neg2 b1)
  have b71 : ¬ v 71 := u9x1 (d9827 v h) (neg2 b85) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b81 : ¬ v 81 := u4x2 h.g34.c6441 b4 b71 b46
  have b78 : v 78 := u4x2 h.g34.c6438 b4 b71 b46
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b69 : v 69 := u9x0 (d9825 v h) (neg2 b78) b62 b46 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b27 : v 27 := u5x3 h.g14.c2860 (neg2 b85) b22 (neg2 b53) b70
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d9841 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 77 ∨ v 32 ∨ ¬ v 46 ∨ v 62 ∨ ¬ v 39 ∨ ¬ v 40 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b69 : v 69 := u5x4 h.g13.c2665 (neg2 b78) b22 (neg2 b53) b62
  have b28 : v 28 := u5x4 h.g13.c2667 (neg2 b78) b22 (neg2 b53) b62
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b91 : v 91 := u5x4 h.g31.c5089 (neg2 b69) b36 b77 (neg2 b78)
  have b42 : ¬ v 42 := u4x3 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28)
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b76 : v 76 := u5x2 h.g48.c8360 (neg2 b57) b7 b42 (neg2 b91)
  exact u4x4 h.g43.c7662 b27 (neg2 b76) b81 b48

theorem d9842 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 62 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b46 : v 46 := u7x0 (d9840 v h) b62 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b85 : v 85 := u12x0 (d9841 v h) b77 b32 (neg2 b46) b62 (neg2 b39) (neg2 b40) b33 b47 b7 b6 (neg2 b1)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b88 : v 88 := u12x3 (d9830 v h) b77 b62 (neg2 b85) b32 b36 b33 b47 b7 b6 b70 (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b71 : ¬ v 71 := u4x0 (d9517 v h) b36 (neg2 b88) (neg2 b85)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g35.c6644 b32 b82 (neg2 b88)
  have b74 : v 74 := u9x3 (d9792 v h) b69 (neg2 b78) b62 (neg2 b46) (neg2 b5) (neg2 b53) (neg2 b43) (neg2 b1)
  exact u5x5 h.g5.c612 (neg2 b74) b4 b54 b6 b7

theorem d9843 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 77 ∨ v 32 ∨ ¬ v 46 ∨ v 62 ∨ ¬ v 39 ∨ ¬ v 40 ∨ v 33 ∨ v 47 ∨ ¬ v 53 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b28 : v 28 := u5x1 h.g47.c8256 (neg2 b53) (neg2 b77) b82 b49
  exact u4x4 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28) (neg2 b42)

theorem d9844 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 32 ∨ v 62 ∨ v 33 ∨ v 47 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b22 : v 22 := u5x1 h.g13.c2665 (neg2 b78) (neg2 b53) b62 b69
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9845 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 85 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 46 ∨ ¬ v 39 ∨ v 36 ∨ v 33 ∨ ¬ v 29 ∨ v 47 ∨ v 50 ∨ ¬ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b42 : ¬ v 42 := u4x2 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  exact u4x4 h.g18.c3457 (neg2 b89) b33 b63 b70

theorem d9846 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b46 : v 46 := u7x0 (d9840 v h) b62 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b77 : v 77 := u7x0 (d9842 v h) b62 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b85 : v 85 := u12x0 (d9843 v h) (neg2 b77) b32 (neg2 b46) b62 (neg2 b39) (neg2 b40) b33 b47 (neg2 b53) b7 b4
  have b69 : ¬ v 69 := u14x0 (d9845 v h) (neg2 b85) (neg2 b54) (neg2 b77) (neg2 b46) (neg2 b39) b36 b33 (neg2 b29) b47 b50 (neg2 b43) b6 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b78 : ¬ v 78 := u9x1 (d9844 v h) b69 b32 b62 b33 b47 (neg2 b5) (neg2 b53) (neg2 b1)
  have b89 : v 89 := u4x3 h.g35.c6643 (neg2 b54) b32 b82
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  have b34 : v 34 := u4x2 h.g18.c3463 (neg2 b89) b33 b70
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b39) (neg2 b26) (neg2 b40)
  have b42 : ¬ v 42 := u4x2 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b49)
  have b74 : v 74 := u6x1 (d9507 v h) (neg2 b34) (neg2 b29) (neg2 b43) b81 (neg2 b85)
  have b68 : v 68 := u5x4 h.g13.c2557 (neg2 b74) b25 (neg2 b53) b61
  exact u10x10 (d9389 v h) (neg2 b5) (neg2 b68) (neg2 b29) b33 (neg2 b1) (neg2 b43) b62 b42 b81 (neg2 b85)

theorem d9847 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 46 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 40 ∨ v 33 ∨ ¬ v 29 ∨ v 47 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b81 : ¬ v 81 := u5x3 h.g37.c6900 (neg2 b64) b4 b77 b46
  have b84 : v 84 := u5x3 h.g37.c6897 (neg2 b64) b4 b77 b46
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b85 : ¬ v 85 := u5x0 h.g21.c3829 b36 (neg2 b55) (neg2 b62) b70
  have b60 : ¬ v 60 := u4x3 h.g14.c2832 (neg2 b84) b28 (neg2 b53)
  have b35 : v 35 := u4x1 h.g46.c8077 b7 (neg2 b84) b85
  have b49 : v 49 := u4x3 h.g24.c4107 b46 b47 b60
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d9848 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 84 ∨ v 46 ∨ ¬ v 62 ∨ v 36 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b74 : ¬ v 74 := u5x2 h.g37.c6906 (neg2 b64) b4 b84 b46
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b55 : v 55 := u7x0 (d9600 v h) b7 b47 b46 b26 b33 b6
  have b81 : v 81 := u4x2 h.g39.c7167 b26 b74 b47
  have b71 : ¬ v 71 := u5x0 h.g20.c3640 b36 (neg2 b55) (neg2 b62) b68
  exact u4x4 h.g34.c6441 b4 b71 (neg2 b81) b46

theorem d9849 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 77 ∨ v 46 ∨ ¬ v 62 ∨ ¬ v 39 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b32 : v 32 := u5x2 h.g37.c6915 (neg2 b64) b4 b84 b46
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  have b26 : v 26 := u10x0 (d9848 v h) b84 b46 (neg2 b62) b36 b33 b47 b7 b6 b4
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b27 : v 27 := u5x3 h.g13.c2671 (neg2 b78) b22 (neg2 b53) b69
  have b60 : ¬ v 60 := u5x3 h.g13.c2668 (neg2 b78) b22 (neg2 b53) b69
  have b61 : v 61 := u4x3 h.g13.c2640 (neg2 b77) b28 (neg2 b53)
  have b41 : ¬ v 41 := u4x3 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27)
  have b67 : v 67 := u4x3 h.g23.c4105 b46 b47 b60
  have b91 : ¬ v 91 := u5x0 h.g19.c3514 b35 b33 (neg2 b61) b70
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u5x5 h.g30.c5044 (neg2 b67) b22 (neg2 b71) (neg2 b78) b91

theorem d9850 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b62 : v 62 := u6x0 (d9846 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b77 : v 77 := u13x0 (d9847 v h) b46 (neg2 b62) b36 (neg2 b40) b33 (neg2 b29) b47 b7 (neg2 b43) b6 b70 b4
  have b85 : v 85 := u11x0 (d9849 v h) (neg2 b77) b46 (neg2 b62) (neg2 b39) b33 b47 b7 b6 b70 (neg2 b1)
  have b71 : ¬ v 71 := u9x1 (d9827 v h) (neg2 b85) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x2 h.g34.c6441 b4 b71 b46
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b26 : v 26 := u7x4 (d9600 v h) b55 b7 b47 b46 b33 b6
  have b91 : v 91 := u5x4 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b84
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  exact u4x4 h.g46.c8147 b28 (neg2 b77) b81 (neg2 b91)

theorem d9851 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 77 ∨ v 32 ∨ ¬ v 64 ∨ v 69 ∨ ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b78 : v 78 := u7x0 (d9818 v h) b85 b36 (neg2 b39) b7 b6 b4
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b27 : v 27 := u5x3 h.g13.c2671 (neg2 b78) b22 (neg2 b53) b69
  have b41 : ¬ v 41 := u4x3 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b48 : v 48 := u5x4 h.g44.c7875 (neg2 b64) b6 b77 b41
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d9852 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 49 ∨ ¬ v 62 ∨ v 36 ∨ ¬ v 40 ∨ v 33 ∨ v 47 ∨ v 7 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b81 : ¬ v 81 := u5x0 h.g6.c801 b4 b55 b6 b7
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b91 : v 91 := u5x4 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b84
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  exact u5x5 h.g15.c3016 (neg2 b91) b28 (neg2 b53) b63 b70

theorem d9853 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u6x0 (d9823 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b39 : v 39 := u7x1 (d9832 v h) b36 b7 (neg2 b43) b6 b70 (neg2 b1)
  have b62 : v 62 := u6x0 (d9846 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b46 : v 46 := u6x0 (d9850 v h) b7 (neg2 b43) b6 b70 (neg2 b1)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b85 : ¬ v 85 := u11x0 (d9852 v h) b49 (neg2 b62) b36 (neg2 b40) b33 b47 b7 b6 b70 b4
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b77 : v 77 := u12x1 (d9851 v h) b85 b32 (neg2 b64) b69 (neg2 b39) (neg2 b40) (neg2 b29) b7 (neg2 b43) b6 (neg2 b1)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  exact u4x4 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28) (neg2 b42)

theorem d9854 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 5 ∨ v 81 ∨ v 47 ∨ v 49 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u4x0 h.g46.c8139 b74 b81 b49
  have b26 : v 26 := u4x0 h.g39.c7167 b74 b81 b47
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d9855 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 29 ∨ v 36 ∨ v 46 ∨ v 82 ∨ v 47 ∨ v 49 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u4x2 h.g24.c4110 b46 b47 b49
  have b56 : ¬ v 56 := u4x0 h.g36.c6690 b46 (neg2 b74) b82
  have b61 : v 61 := u5x3 h.g24.c4215 (neg2 b74) b46 b47 b49
  have b90 : ¬ v 90 := u5x0 h.g8.c1036 b6 b56 b63 b70
  exact u4x4 h.g29.c4894 (neg2 b61) b29 b36 b90

theorem d9856 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 36 ∨ v 81 ∨ v 46 ∨ v 82 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b74 : ¬ v 74 := u9x0 (d9855 v h) b29 b36 b46 b82 b47 b49 b6 b70
  have b28 : v 28 := u4x0 h.g46.c8139 b74 b81 b49
  have b5 : ¬ v 5 := u6x1 (d9854 v h) b74 b81 b47 b49 (neg2 b7)
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  exact u4x4 h.g27.c4570 b22 b29 b36 b88

theorem d9857 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 81 ∨ v 46 ∨ v 84 ∨ v 82 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b48 : v 48 := u4x2 h.g24.c4113 b46 b47 b49
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u10x0 (d9856 v h) b36 b81 b46 b82 b47 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b64 : ¬ v 64 := u5x0 h.g44.c7885 b6 b34 b84 b91
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b50 : v 50 := u4x1 h.g12.c2389 b22 (neg2 b60) b64
  exact u5x5 h.g5.c619 (neg2 b74) b4 (neg2 b50) b6 b68

theorem d9858 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 29 ∨ v 46 ∨ v 84 ∨ v 82 ∨ v 47 ∨ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u5x0 h.g37.c6906 b4 (neg2 b74) b84 b46
  have b61 : v 61 := u5x3 h.g24.c4215 (neg2 b74) b46 b47 b49
  have b50 : ¬ v 50 := u5x0 h.g35.c6528 b4 (neg2 b74) b82 b46
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d9859 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 81 ∨ v 46 ∨ v 84 ∨ v 82 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b74 : ¬ v 74 := u8x0 (d9858 v h) b29 b46 b84 b82 b47 b49 b4
  have b28 : v 28 := u4x0 h.g46.c8139 b74 b81 b49
  have b5 : ¬ v 5 := u6x1 (d9854 v h) b74 b81 b47 b49 (neg2 b7)
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  exact u4x4 h.g27.c4564 b22 b29 b81 b88

theorem d9860 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b48 : v 48 := u4x2 h.g24.c4113 b46 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g24.c4110 b46 b47 b49
  have b81 : ¬ v 81 := u5x0 h.g26.c4404 b46 b47 b62 b49
  have b36 : v 36 := u10x0 (d9857 v h) b81 b46 b84 b82 b47 (neg2 b43) b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : v 29 := u10x0 (d9859 v h) b81 b46 b84 b82 b47 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b56 : ¬ v 56 := u6x1 (d9395 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u5x5 h.g14.c2845 (neg2 b85) b22 b56 b63 b70

theorem d9861 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 33 ∨ v 74 ∨ ¬ v 71 ∨ ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 84 ∨ v 47 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c502 b4 b53 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c503 b4 b53 b6
  have b26 : v 26 := u5x1 h.g41.c7482 (neg2 b67) b33 b84 b47
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b40 : v 40 := u5x2 h.g20.c3646 (neg2 b71) b36 b61 b68
  have b91 : v 91 := u5x4 h.g30.c5047 (neg2 b67) b22 (neg2 b71) b36
  have b42 : v 42 := u4x2 h.g46.c8144 b28 b74 (neg2 b91)
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d9862 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 74 ∨ ¬ v 71 ∨ ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 84 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b53 : v 53 := u12x0 (d9861 v h) b33 b74 (neg2 b71) (neg2 b5) b36 b29 b84 b47 (neg2 b7) b6 (neg2 b1)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b89 : v 89 := u5x4 h.g28.c4678 (neg2 b53) b22 b29 b36
  have b61 : v 61 := u5x3 h.g12.c2476 (neg2 b71) b22 (neg2 b53) b68
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d9863 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 85 ∨ ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b46 : v 46 := u7x0 (d9860 v h) b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6448 b4 (neg2 b81) b85
  have b33 : v 33 := u12x0 (d9862 v h) b74 (neg2 b71) (neg2 b5) b36 b29 b84 b47 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b25 : ¬ v 25 := u4x2 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b46)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  exact u5x5 h.g14.c2757 (neg2 b81) b25 b26 b62 b28

theorem d9864 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 78 ∨ ¬ v 74 ∨ v 81 ∨ ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 84 ∨ v 47 ∨ v 62 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b50 : ¬ v 50 := u5x2 h.g5.c619 (neg2 b74) b4 b6 b68
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b40 : v 40 := u4x1 h.g41.c7542 (neg2 b69) b33 b47
  have b27 : v 27 := u4x2 h.g12.c2394 b22 b50 b28
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d9865 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b81 : ¬ v 81 := u11x0 (d9863 v h) b85 (neg2 b5) b36 b29 b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b74 : v 74 := u6x0 (d9854 v h) (neg2 b5) b81 b47 b49 (neg2 b7)
  have b78 : v 78 := u4x2 h.g34.c6445 b4 (neg2 b74) b85
  have b33 : v 33 := u13x0 (d9864 v h) (neg2 b78) (neg2 b74) b81 (neg2 b5) b36 b29 b84 b47 b62 (neg2 b7) b6 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u4x4 h.g27.c4570 b22 b29 b36 b88

theorem d9866 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 36 ∨ v 29 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b85 : v 85 := u10x0 (d9865 v h) (neg2 b5) b36 b29 b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b88 : ¬ v 88 := u5x3 (d9401 v h) b29 b62 b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4571 b29 b36 (neg2 b85)
  have b81 : ¬ v 81 := u5x2 (d8935 v h) b29 b84 b36 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  have b26 : v 26 := u4x0 h.g39.c7165 b74 b81 b88
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9867 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u7x0 (d9860 v h) b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u9x0 (d9866 v h) b36 b29 b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b25 : ¬ v 25 := u4x2 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b46)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b81 : ¬ v 81 := u5x0 h.g13.c2738 b25 b55 b62 (neg2 b67)
  have b74 : ¬ v 74 := u5x0 h.g13.c2549 b25 b54 b61 (neg2 b67)
  exact u4x4 h.g46.c8139 b28 b74 b81 b49

theorem d9868 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 39 ∨ ¬ v 36 ∨ v 47 ∨ v 62 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : v 41 := u4x2 h.g20.c3627 b39 b40 b42
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b83 : ¬ v 83 := u5x0 h.g26.c4458 b48 b47 b62 b49
  have b26 : v 26 := u5x1 h.g39.c7281 (neg2 b60) b76 b40 b47
  have b28 : v 28 := u5x1 h.g48.c8436 (neg2 b60) b76 b83 b49
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d9869 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 69 ∨ v 89 ∨ ¬ v 67 ∨ v 39 ∨ v 42 ∨ v 29 ∨ v 82 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b71 : v 71 := u4x1 h.g34.c6442 b4 b39 b85
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b53 : ¬ v 53 := u5x0 h.g28.c4672 b22 b29 b82 b89
  have b60 : ¬ v 60 := u5x3 h.g12.c2471 (neg2 b71) b22 b54 (neg2 b67)
  exact u4x4 h.g20.c3602 b39 b53 b60 (neg2 b69)

theorem d9870 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 54 ∨ ¬ v 67 ∨ v 42 ∨ v 29 ∨ v 84 ∨ v 49 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b22 : v 22 := u5x1 h.g30.c5051 (neg2 b67) b29 b84 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  exact u4x4 h.g46.c8145 b28 b74 b42 b49

theorem d9871 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u7x0 (d9860 v h) b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : v 36 := u8x0 (d9867 v h) b29 b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b5 : ¬ v 5 := u8x0 (d9868 v h) b39 (neg2 b36) b47 b62 (neg2 b7) (neg2 b43) (neg2 b1)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b85 : ¬ v 85 := u10x0 (d9870 v h) b54 (neg2 b67) b42 b29 b84 b49 (neg2 b7) b6 (neg2 b1)
  have b74 : ¬ v 74 := u4x1 h.g35.c6451 b4 b39 b85
  have b69 : ¬ v 69 := u11x1 (d9869 v h) b85 b89 (neg2 b67) b39 b42 b29 b82 b49 (neg2 b7) (neg2 b1)
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b81 : ¬ v 81 := u5x0 h.g6.c811 b4 b5 b62 b69
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u4x4 h.g27.c4564 b22 b29 b81 b88

theorem d9872 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 32 ∨ ¬ v 29 ∨ v 47 ∨ v 62 ∨ v 49 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b81 : ¬ v 81 := u5x0 h.g16.c3243 b32 b33 b62 b35
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d9873 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 50 ∨ v 64 ∨ v 90 ∨ v 32 ∨ ¬ v 46 ∨ v 47 ∨ v 62 ∨ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u4x2 h.g19.c3526 b36 b50 b64
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  have b39 : v 39 := u5x3 h.g36.c6730 (neg2 b57) b4 b32 b90
  have b83 : v 83 := u5x3 h.g36.c6724 (neg2 b57) b4 b32 b90
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  exact u5x5 h.g26.c4458 (neg2 b83) b48 b47 b62 b49

theorem d9874 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b46 : v 46 := u7x0 (d9860 v h) b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b29 : v 29 := u7x0 (d9871 v h) b47 b62 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b5 : ¬ v 5 := u9x0 (d9872 v h) b32 (neg2 b29) b47 b62 b49 (neg2 b7) b6 (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b50 : ¬ v 50 := u5x0 h.g35.c6535 b4 b32 b82 b89
  have b36 : v 36 := u10x0 (d9873 v h) b50 b64 b90 b32 (neg2 b46) b47 b62 b49 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b63 : ¬ v 63 := u6x1 (d9391 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b85 : v 85 := u4x3 h.g35.c6460 b4 b32 b39
  have b22 : v 22 := u5x1 h.g14.c2846 (neg2 b85) b56 b63 (neg2 b67)
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7) (neg2 b28)

theorem d9875 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 90 ∨ v 89 ∨ ¬ v 67 ∨ v 88 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 7 ∨ ¬ v 43 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b91 : v 91 := u5x4 h.g41.c7462 (neg2 b67) b26 b77 b84
  have b63 : v 63 := u4x3 h.g15.c3027 (neg2 b91) b28 b26
  have b27 : v 27 := u5x3 h.g15.c3031 (neg2 b91) b28 b26 b70
  have b48 : ¬ v 48 := u4x3 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27)
  have b76 : ¬ v 76 := u5x0 h.g25.c4254 b48 b54 (neg2 b63) b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  exact u5x5 h.g49.c8516 (neg2 b63) b49 b76 b83 (neg2 b91)

theorem d9876 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 46 ∨ v 42 ∨ v 89 ∨ ¬ v 67 ∨ v 62 ∨ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u5x2 h.g25.c4386 (neg2 b81) b46 b62 b49
  have b74 : ¬ v 74 := u4x1 h.g35.c6450 b4 (neg2 b81) b46
  have b32 : v 32 := u4x1 h.g35.c6459 b4 (neg2 b81) b46
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b25 : ¬ v 25 := u4x0 h.g3.c333 (neg2 b32) (neg2 b28) (neg2 b35)
  exact u5x5 h.g37.c6981 (neg2 b67) b25 b77 (neg2 b81) b46

theorem d9877 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 42 ∨ v 29 ∨ v 89 ∨ v 88 ∨ ¬ v 47 ∨ v 62 ∨ ¬ v 7 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b81 : ¬ v 81 := u8x0 (d9876 v h) b46 b42 b89 (neg2 b67) b62 b49 b4
  have b22 : v 22 := u4x0 h.g27.c4564 b29 b81 b88
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b74 : v 74 := u4x1 h.g46.c8145 b28 b42 b49
  have b75 : ¬ v 75 := u4x1 h.g39.c7174 b26 b81 b88
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b78 : v 78 := u4x2 h.g34.c6447 b4 (neg2 b74) b46
  have b68 : v 68 := u5x4 h.g5.c628 (neg2 b74) b4 b5 b6
  have b55 : ¬ v 55 := u5x0 h.g47.c8301 b42 b75 b82 b49
  exact u5x5 h.g16.c3143 (neg2 b78) b29 b55 b62 (neg2 b68)

theorem d9878 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 81 ∨ v 48 ∨ ¬ v 60 ∨ ¬ v 46 ∨ v 29 ∨ v 90 ∨ ¬ v 67 ∨ v 88 ∨ ¬ v 47 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u4x2 h.g27.c4567 b22 b29 b88
  have b26 : v 26 := u4x1 h.g12.c2408 b22 (neg2 b60) (neg2 b67)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b46) (neg2 b26) (neg2 b47)
  exact u5x5 h.g36.c6790 (neg2 b60) b25 b76 (neg2 b81) b90

theorem d9879 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 60 ∨ ¬ v 41 ∨ ¬ v 36 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b27 : ¬ v 27 := u4x2 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b41)
  have b76 : v 76 := u5x2 h.g48.c8442 (neg2 b60) b28 b42 b49
  exact u5x5 h.g13.c2625 (neg2 b76) b27 b26 (neg2 b60) b28

theorem d9880 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u6x0 (d9874 v h) b62 (neg2 b43) b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b36 : v 36 := u12x0 (d9875 v h) b29 b90 b89 (neg2 b67) b88 (neg2 b47) b62 (neg2 b7) (neg2 b43) b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b46 : v 46 := u11x0 (d9877 v h) b42 b29 b89 b88 (neg2 b47) b62 (neg2 b7) (neg2 b43) b6 (neg2 b1)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b41 : v 41 := u4x2 h.g20.c3627 b39 b40 b42
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  have b22 : ¬ v 22 := u8x0 (d9879 v h) (neg2 b60) (neg2 b41) (neg2 b36) (neg2 b47) (neg2 b7) (neg2 b43) (neg2 b1)
  have b81 : v 81 := u4x2 h.g27.c4564 b22 b29 b88
  exact u11x11 (d9878 v h) b22 (neg2 b81) b48 (neg2 b60) (neg2 b46) b29 b90 (neg2 b67) b88 (neg2 b47) b6

theorem d9881 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 46 ∨ v 36 ∨ v 89 ∨ v 62 ∨ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u5x2 h.g25.c4386 (neg2 b81) b46 b62 b49
  have b71 : v 71 := u4x1 h.g34.c6441 b4 (neg2 b81) b46
  exact u4x4 h.g28.c4723 (neg2 b55) b36 (neg2 b71) b89

theorem d9882 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 36 ∨ v 33 ∨ v 35 ∨ v 89 ∨ v 88 ∨ v 5 ∨ v 62 ∨ v 49 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b81 : ¬ v 81 := u7x0 (d9881 v h) b46 b36 b89 b62 b49 b4
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b68 : v 68 := u5x4 h.g5.c628 (neg2 b74) b4 b5 b6
  have b61 : v 61 := u5x3 h.g24.c4197 (neg2 b74) b46 b54 b49
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  exact u5x5 h.g19.c3497 (neg2 b91) b35 b56 (neg2 b61) (neg2 b68)

theorem d9883 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 33 ∨ v 35 ∨ v 89 ∨ v 64 ∨ v 62 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 h.g35.c6535 b4 b32 b82 b89
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b81 : ¬ v 81 := u5x0 h.g16.c3243 b32 b33 b62 b35
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7) (neg2 b28)

theorem d9884 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b47 : v 47 := u6x0 (d9874 v h) b62 (neg2 b43) b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b29 : v 29 := u6x0 (d9880 v h) b62 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b32 : v 32 := u9x0 (d9883 v h) b33 b35 b89 b64 b62 b49 (neg2 b7) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b36 : v 36 := u12x1 (d9882 v h) b46 b33 b35 b89 b88 b5 b62 b49 (neg2 b7) b6 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u5x5 h.g12.c2468 (neg2 b71) b22 b54 b61 (neg2 b67)

theorem d9885 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 47 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  exact u4x4 h.g5.c665 (neg2 b76) b6 b54 (neg2 b64)

theorem d9886 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u5x0 (d9884 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : v 36 := u7x0 (d9885 v h) b29 b47 (neg2 b62) (neg2 b7) b6 b70
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b48 : v 48 := u4x1 h.g25.c4275 (neg2 b76) b47 b49
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7585 b6 (neg2 b76) b41
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  exact u5x5 h.g26.c4416 (neg2 b82) b47 b55 (neg2 b63) b49

theorem d9887 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 62 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  exact u4x4 h.g40.c7353 (neg2 b62) b40 b33 b47

theorem d9888 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u5x0 (d9884 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u6x0 (d9886 v h) b47 (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b42 : v 42 := u4x1 h.g49.c8514 (neg2 b62) b35 b49
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b5 : ¬ v 5 := u7x0 (d9887 v h) (neg2 b42) (neg2 b29) b47 (neg2 b62) (neg2 b7) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  exact u5x5 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b82 b89

theorem d9889 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u5x0 (d9888 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b62 : v 62 := u5x0 (d9884 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : v 36 := u4x1 h.g30.c4921 (neg2 b62) b29 b90
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  have b41 : v 41 := u4x1 h.g21.c3789 (neg2 b76) b40 b42
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  exact u4x4 h.g42.c7581 b6 (neg2 b76) b78 b48

theorem d9890 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u5x0 (d9853 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b62 : v 62 := u5x0 (d9884 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b47 : v 47 := u5x0 (d9888 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b29 : v 29 := u5x0 (d9889 v h) (neg2 b43) b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b42 : v 42 := u4x1 h.g49.c8514 (neg2 b62) b35 b49
  have b40 : v 40 := u4x1 h.g40.c7351 (neg2 b62) b33 b90
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b41 : v 41 := u5x3 h.g43.c7693 (neg2 b50) b6 (neg2 b76) b89
  have b83 : ¬ v 83 := u5x3 h.g43.c7690 (neg2 b50) b6 (neg2 b76) b89
  have b82 : v 82 := u5x3 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b89
  have b61 : ¬ v 61 := u5x3 h.g16.c3254 (neg2 b82) b33 b55 (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b91 : v 91 := u4x3 h.g41.c7510 (neg2 b68) b33 (neg2 b82)
  have b56 : ¬ v 56 := u5x2 h.g25.c4260 (neg2 b76) b48 b61 b49
  exact u4x4 h.g18.c3495 (neg2 b91) b35 b56 b63

theorem d9891 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4896 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  have b85 : ¬ v 85 := u5x1 (d9700 v h) b36 b29 b43 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4321 b43 b47 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g24.c4132 b43 b47 b61 b68
  exact u4x4 h.g34.c6436 b4 b71 b78 b85

theorem d9892 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 29 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9891 v h) b29 b47 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : v 33 := u7x1 (d9833 v h) b40 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b69 : v 69 := u10x0 (d9821 v h) b62 b46 b40 b29 b47 b7 b6 b70 (neg2 b1)
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b78 : ¬ v 78 := u5x3 h.g28.c4686 (neg2 b54) b29 b75 b43
  have b74 : ¬ v 74 := u4x1 h.g34.c6447 b4 b78 b46
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b25 : ¬ v 25 := u4x0 h.g2.c331 (neg2 b32) (neg2 b26) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u5x3 h.g35.c6603 (neg2 b53) b25 b75 b46
  exact u4x4 h.g27.c4566 b22 b29 b81 b43

theorem d9893 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 55 ∨ ¬ v 81 ∨ v 39 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 53 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : v 32 := u8x6 (d9650 v h) b89 b7 (neg2 b81) b47 b40 b39 b6
  have b74 : ¬ v 74 := u4x2 h.g36.c6667 (neg2 b55) b39 b89
  have b75 : v 75 := u5x2 h.g36.c6655 (neg2 b55) b39 (neg2 b81) b89
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7533 b40 (neg2 b75) b47
  have b25 : ¬ v 25 := u4x0 h.g2.c331 (neg2 b32) (neg2 b26) (neg2 b33)
  exact u5x5 h.g13.c2746 (neg2 b81) b25 (neg2 b53) b62 b69

theorem d9894 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 40 ∨ v 29 ∨ v 47 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  exact u4x4 h.g42.c7584 b6 (neg2 b76) (neg2 b83) b48

theorem d9895 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 89 ∨ v 39 ∨ ¬ v 33 ∨ v 40 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  exact u11x11 (d9893 v h) b89 (neg2 b55) (neg2 b81) b39 (neg2 b33) b40 (neg2 b53) b7 b47 b62 b6

theorem d9896 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 49 ∨ v 29 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : v 46 := u8x0 (d9892 v h) b29 b7 b47 b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9891 v h) b29 b47 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : v 33 := u7x1 (d9833 v h) b40 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b89 : ¬ v 89 := u9x0 (d9894 v h) (neg2 b42) (neg2 b49) b40 b29 b47 b43 b6 b70
  have b81 : ¬ v 81 := u10x0 (d9895 v h) b89 b39 (neg2 b33) b40 b7 b47 b62 b6 b4
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  have b75 : ¬ v 75 := u4x1 h.g39.c7176 b26 b81 b47
  have b82 : v 82 := u5x3 h.g47.c8245 (neg2 b53) b28 b75 b89
  exact u5x5 h.g14.c2775 (neg2 b82) b26 (neg2 b53) b62 b28

theorem d9897 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 55 ∨ ¬ v 81 ∨ v 42 ∨ ¬ v 49 ∨ ¬ v 46 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 53 ∨ v 47 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b63 : ¬ v 63 := u4x0 h.g40.c7371 b47 (neg2 b75) b40
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b85 : v 85 := u4x3 h.g35.c6457 b4 b32 (neg2 b81)
  have b22 : v 22 := u5x1 h.g14.c2854 (neg2 b85) (neg2 b53) b63 b70
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5) (neg2 b26)

theorem d9898 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 42 ∨ ¬ v 49 ∨ ¬ v 46 ∨ v 40 ∨ v 29 ∨ v 7 ∨ v 47 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b89 : v 89 := u12x0 (d9897 v h) (neg2 b55) (neg2 b81) b42 (neg2 b49) (neg2 b46) b40 (neg2 b5) (neg2 b53) b47 b70 (neg2 b1)
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b75 : ¬ v 75 := u5x2 h.g40.c7370 (neg2 b63) b47 b40 (neg2 b89)
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  exact u5x5 h.g44.c7879 (neg2 b64) b6 (neg2 b76) (neg2 b83) b91

theorem d9899 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 29 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u8x0 (d9892 v h) b29 b7 b47 b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9891 v h) b29 b47 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b42 : ¬ v 42 := u9x0 (d9896 v h) (neg2 b49) b29 b7 b47 b62 b6 b70 (neg2 b1)
  have b81 : ¬ v 81 := u11x0 (d9898 v h) b42 (neg2 b49) (neg2 b46) b40 b29 b7 b47 b6 b70 (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b75 : ¬ v 75 := u4x1 h.g39.c7176 b26 b81 b47
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b54 : v 54 := u5x2 h.g5.c612 (neg2 b74) b4 b6 b7
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b78 : ¬ v 78 := u4x2 h.g28.c4704 (neg2 b54) b29 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b85 : v 85 := u4x3 h.g34.c6445 b4 (neg2 b74) b78
  exact u5x5 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b63 b70

theorem d9900 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u7x0 (d9891 v h) b29 b47 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b49 : ¬ v 49 := u8x0 (d9899 v h) b29 b7 b47 b62 b6 b70 (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b22 : v 22 := u5x1 h.g28.c4674 (neg2 b53) b29 b82 b43
  have b74 : ¬ v 74 := u5x0 h.g5.c612 b4 b54 b6 b7
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  exact u4x4 h.g39.c7173 b26 b74 b40 b47

theorem d9901 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 46 ∨ v 36 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u5x4 h.g26.c4402 (neg2 b81) b46 b47 b62
  have b71 : v 71 := u4x1 h.g34.c6441 b4 (neg2 b81) b46
  exact u4x4 h.g31.c5103 (neg2 b69) b36 (neg2 b71) b43

theorem d9902 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 40 ∨ v 33 ∨ v 7 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b39 : v 39 := u8x2 (d9829 v h) b46 b36 b33 b47 b7 b6 (neg2 b1)
  have b81 : ¬ v 81 := u7x0 (d9901 v h) b46 b36 b47 b62 b43 b4
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b39) (neg2 b26) (neg2 b40)
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b75 : v 75 := u5x2 h.g28.c4662 (neg2 b53) b22 b36 b43
  have b82 : v 82 := u5x3 h.g35.c6609 (neg2 b53) b25 (neg2 b74) b46
  have b61 : ¬ v 61 := u4x0 h.g40.c7323 b33 (neg2 b82) b47
  have b68 : ¬ v 68 := u5x0 h.g41.c7503 b33 (neg2 b75) (neg2 b82) b47
  exact u4x4 h.g24.c4240 (neg2 b75) b47 b61 b68

theorem d9903 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 36 ∨ v 33 ∨ v 7 ∨ v 47 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b71 : ¬ v 71 := u4x2 h.g28.c4725 (neg2 b55) b36 b43
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b91 : v 91 := u5x4 h.g44.c7879 (neg2 b64) b6 (neg2 b76) (neg2 b83)
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  exact u4x4 h.g45.c8060 b7 b71 (neg2 b84) (neg2 b91)

theorem d9904 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 40 ∨ v 50 ∨ ¬ v 53 ∨ v 62 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b57 : v 57 := u4x2 h.g12.c2388 b22 b50 b28
  have b78 : ¬ v 78 := u5x0 h.g13.c2667 b22 (neg2 b53) b62 b28
  have b90 : v 90 := u5x4 h.g36.c6721 (neg2 b57) b4 (neg2 b74) b39
  exact u4x4 h.g42.c7571 b6 b71 b78 (neg2 b90)

theorem d9905 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 71 ∨ v 22 ∨ ¬ v 26 ∨ v 36 ∨ ¬ v 40 ∨ v 50 ∨ ¬ v 53 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  exact u5x5 h.g14.c2860 (neg2 b85) b22 (neg2 b53) b27 b70

theorem d9906 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b29 : v 29 := u7x0 (d9900 v h) b7 b47 b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : v 40 := u7x0 (d9833 v h) b33 b47 (neg2 b5) (neg2 b53) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c88 (neg2 b1) (neg2 b5) (neg2 b40)
  have b46 : v 46 := u9x0 (d9902 v h) (neg2 b40) b33 b7 b47 b62 b43 b6 (neg2 b1)
  have b81 : ¬ v 81 := u9x0 (d9903 v h) b36 b33 b7 b47 b43 b6 b70 b4
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b42 : v 42 := u10x0 (d9905 v h) b71 b22 (neg2 b26) b36 (neg2 b40) b50 (neg2 b53) b7 b70
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b49 : ¬ v 49 := u13x1 (d9904 v h) (neg2 b42) (neg2 b74) b71 b22 (neg2 b26) (neg2 b46) (neg2 b40) b50 (neg2 b53) b62 b6 b4
  have b78 : ¬ v 78 := u5x0 h.g13.c2667 b22 (neg2 b53) b62 b28
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d9907 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 5 ∨ v 36 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b29 : v 29 := u7x1 (d9891 v h) b36 b47 b62 b43 b70 b4
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b81 : ¬ v 81 := u7x0 (d9901 v h) b46 b36 b47 b62 b43 b4
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b88 : v 88 := u4x3 h.g46.c8155 b28 b35 b81
  have b56 : ¬ v 56 := u4x0 h.g36.c6690 b46 (neg2 b74) b82
  exact u5x5 h.g7.c988 (neg2 b88) b4 b56 b6 b70

theorem d9908 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 42 ∨ ¬ v 49 ∨ ¬ v 81 ∨ ¬ v 46 ∨ v 68 ∨ v 82 ∨ v 33 ∨ ¬ v 5 ∨ v 35 ∨ v 36 ∨ ¬ v 7 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b88 : ¬ v 88 := u4x3 h.g34.c6440 b4 b71 (neg2 b81)
  have b54 : v 54 := u5x2 h.g5.c610 (neg2 b74) b4 b6 b68
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b25 : ¬ v 25 := u4x0 h.g3.c375 (neg2 b46) (neg2 b28) (neg2 b49)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  exact u5x5 h.g13.c2566 (neg2 b74) b25 b26 b61 b68

theorem d9909 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 81 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b32 : v 32 := u5x1 h.g16.c3243 (neg2 b81) b33 b62 b35
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  exact u5x5 h.g14.c2757 (neg2 b81) b25 b26 b62 b28

theorem d9910 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 85 ∨ v 33 ∨ v 36 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  exact u4x4 h.g40.c7380 (neg2 b63) b47 b33 b40

theorem d9911 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 5 ∨ v 36 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u8x0 (d9907 v h) (neg2 b5) b36 b47 b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b29 : v 29 := u7x1 (d9891 v h) b36 b47 b62 b43 b70 b4
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b22 : ¬ v 22 := u7x0 (d9909 v h) (neg2 b81) (neg2 b5) (neg2 b29) (neg2 b7) b62 (neg2 b1)
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b54 : v 54 := u5x2 h.g5.c610 (neg2 b74) b4 b6 b68
  have b40 : v 40 := u6x0 (d9910 v h) (neg2 b85) b33 b36 b47 b70
  have b49 : v 49 := u4x3 h.g47.c8292 (neg2 b54) b35 b82
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  exact u16x16 (d9908 v h) b22 b42 (neg2 b49) (neg2 b81) (neg2 b46) b68 b82 b33 (neg2 b5) b35 b36 (neg2 b7) b43 b6 b70 b4

theorem d9912 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 36 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b29 : v 29 := u7x1 (d9891 v h) b36 b47 b62 b43 b70 b4
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b81 : ¬ v 81 := u8x0 (d9911 v h) (neg2 b5) b36 b47 b62 b6 b70 (neg2 b1)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b88 : v 88 := u4x3 h.g46.c8155 b28 b35 b81
  have b54 : v 54 := u5x2 h.g5.c610 (neg2 b74) b4 b6 b68
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b61 : v 61 := u5x3 h.g24.c4231 (neg2 b75) b47 (neg2 b56) b68
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d9913 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 63 ∨ ¬ v 57 ∨ v 90 ∨ v 5 ∨ ¬ v 29 ∨ v 36 ∨ ¬ v 7 ∨ v 62 ∨ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b32 : v 32 := u5x2 h.g36.c6727 (neg2 b57) b4 (neg2 b81) b90
  have b74 : ¬ v 74 := u5x2 h.g36.c6718 (neg2 b57) b4 (neg2 b81) b90
  have b71 : ¬ v 71 := u4x2 h.g31.c5103 (neg2 b69) b36 b43
  have b22 : v 22 := u4x0 h.g27.c4554 b74 b36 b43
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b55 : ¬ v 55 := u5x2 h.g21.c3827 (neg2 b85) b36 b63 (neg2 b69)
  exact u5x5 h.g13.c2739 (neg2 b81) b25 b55 b62 b28

theorem d9914 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u7x1 (d9891 v h) b36 b47 b62 b43 b70 b4
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b5 : ¬ v 5 := u7x0 (d9912 v h) b36 b47 b62 b6 b70 (neg2 b1)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b48 : v 48 := u4x2 h.g23.c4030 b43 b47 b64
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b81 : ¬ v 81 := u11x0 (d9913 v h) b63 (neg2 b57) b90 b5 (neg2 b29) b36 (neg2 b7) b62 b43 (neg2 b1)
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b50 : ¬ v 50 := u5x0 h.g35.c6526 b4 (neg2 b74) b82 b89
  have b49 : v 49 := u5x4 h.g25.c4323 (neg2 b78) b43 b47 b62
  have b27 : v 27 := u4x2 h.g12.c2393 b22 b50 (neg2 b67)
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9915 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 81 ∨ v 29 ∨ v 40 ∨ ¬ v 5 ∨ v 42 ∨ ¬ v 7 ∨ v 47 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u5x4 (d9576 v h) b47 b46 (neg2 b81) b40
  have b69 : v 69 := u5x4 h.g26.c4402 (neg2 b81) b46 b47 b62
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b50 : ¬ v 50 := u5x0 h.g35.c6522 b4 b75 (neg2 b81) b46
  exact u4x4 h.g15.c3039 b29 b50 (neg2 b61) b35

theorem d9916 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 78 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 5 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9914 v h) b47 b62 b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b46 : v 46 := u10x0 (d9915 v h) (neg2 b81) b29 b40 (neg2 b5) b42 (neg2 b7) b47 b62 b4
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b53 : ¬ v 53 := u7x4 (d9833 v h) b40 b33 b47 (neg2 b5) b70 (neg2 b1)
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b50 : ¬ v 50 := u5x2 h.g6.c808 (neg2 b81) b4 b6 b69
  have b32 : v 32 := u5x1 h.g16.c3241 (neg2 b81) b33 b62 b69
  have b64 : ¬ v 64 := u4x3 h.g4.c503 b4 b53 b6
  have b48 : ¬ v 48 := u4x3 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34)
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d9917 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 35 ∨ v 29 ∨ v 40 ∨ v 42 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c997 (neg2 b88) b4 b6 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b77 : v 77 := u5x2 h.g41.c7521 (neg2 b69) b40 (neg2 b82) b47
  exact u5x5 h.g21.c3809 (neg2 b77) b42 b40 b61 (neg2 b69)

theorem d9918 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 26 ∨ v 35 ∨ ¬ v 81 ∨ v 29 ∨ v 40 ∨ v 42 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u5x4 h.g13.c2755 (neg2 b81) b25 b26 b62
  have b67 : ¬ v 67 := u5x4 h.g13.c2756 (neg2 b81) b25 b26 b62
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b50 : ¬ v 50 := u4x1 h.g4.c511 b4 b6 b67
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  exact u4x4 h.g15.c3039 b29 b50 (neg2 b61) b35

theorem d9919 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 5 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9914 v h) b47 b62 b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b46 : v 46 := u10x0 (d9915 v h) (neg2 b81) b29 b40 (neg2 b5) b42 (neg2 b7) b47 b62 b4
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b33 : v 33 := u10x0 (d9916 v h) b78 (neg2 b81) b29 (neg2 b5) b47 b62 b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b88 : ¬ v 88 := u11x0 (d9917 v h) b35 b29 b40 b42 b47 b62 b43 b6 b70 b4
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b85 : v 85 := u4x3 h.g34.c6448 b4 (neg2 b74) (neg2 b81)
  have b63 : v 63 := u5x3 h.g14.c2863 (neg2 b85) b22 b26 b70
  have b25 : v 25 := u11x0 (d9918 v h) b26 b35 (neg2 b81) b29 b40 b42 b47 b62 b6 b4
  have b49 : v 49 := u4x3 h.g23.c4029 b43 b47 (neg2 b63)
  exact u4x4 h.g3.c375 (neg2 b25) (neg2 b46) (neg2 b28) (neg2 b49)

theorem d9920 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 29 ∨ ¬ v 5 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u6x0 (d9914 v h) b47 b62 b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2838 b28 b26 b62
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  exact u5x5 h.g5.c610 (neg2 b74) b4 b54 b6 b68

theorem d9921 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b22 : ¬ v 22 := u8x0 (d9920 v h) b29 (neg2 b5) b47 b62 b6 b70 (neg2 b1)
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  exact u9x9 (d9919 v h) b22 (neg2 b81) b29 (neg2 b5) b47 b62 b6 b70 (neg2 b1)

theorem d9922 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9914 v h) b47 b62 b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b29 : v 29 := u7x0 (d9921 v h) (neg2 b5) b47 b62 b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b53 : ¬ v 53 := u7x4 (d9833 v h) b40 b33 b47 (neg2 b5) b70 (neg2 b1)
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b67 : v 67 := u4x3 h.g4.c502 b4 b53 b6
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b22 : ¬ v 22 := u4x1 h.g0.c46 (neg2 b1) (neg2 b5) (neg2 b26)
  exact u5x5 h.g30.c5034 (neg2 b67) b22 b77 b84 b43

theorem d9923 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ v 90 ∨ v 89 ∨ v 88 ∨ v 5 ∨ v 42 ∨ ¬ v 7 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b48 : v 48 := u4x2 h.g23.c4030 b43 b47 b64
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b76 : v 76 := u5x2 h.g36.c6709 (neg2 b57) b4 (neg2 b81) b90
  have b74 : ¬ v 74 := u5x2 h.g36.c6718 (neg2 b57) b4 (neg2 b81) b90
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b28 : v 28 := u4x0 h.g46.c8143 b74 b42 b88
  have b78 : ¬ v 78 := u4x2 h.g31.c5082 (neg2 b68) b29 b43
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b49 : v 49 := u4x1 h.g26.c4485 (neg2 b84) b47 b62
  have b50 : ¬ v 50 := u5x0 h.g35.c6520 b4 b75 (neg2 b81) b89
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  exact u4x4 h.g12.c2393 b22 b50 b27 (neg2 b67)

theorem d9924 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 90 ∨ v 89 ∨ v 88 ∨ v 5 ∨ v 42 ∨ ¬ v 7 ∨ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b81 : ¬ v 81 := u13x0 (d9923 v h) b29 b90 b89 b88 b5 b42 (neg2 b7) b47 b62 b43 b6 (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b74 : v 74 := u4x1 h.g46.c8143 b28 b42 b88
  have b77 : ¬ v 77 := u4x1 h.g46.c8146 b28 b81 b88
  have b68 : v 68 := u5x4 h.g5.c628 (neg2 b74) b4 b5 b6
  have b84 : v 84 := u5x3 h.g30.c5061 (neg2 b68) b29 b77 b43
  have b78 : ¬ v 78 := u5x3 h.g31.c5064 (neg2 b68) b29 b77 b43
  have b55 : v 55 := u4x2 h.g14.c2820 (neg2 b84) b28 b62
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  exact u4x4 h.g47.c8305 (neg2 b55) b42 b75 b89

theorem d9925 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u6x0 (d9906 v h) b47 b62 b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9914 v h) b47 b62 b6 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b5 : ¬ v 5 := u6x0 (d9922 v h) b47 b62 b6 b70 (neg2 b1)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b29 : v 29 := u12x0 (d9924 v h) b90 b89 b88 b5 b42 (neg2 b7) b47 b62 b43 b6 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  exact u5x5 h.g30.c5034 (neg2 b67) b22 b77 b84 b43

theorem d9926 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5112 b36 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g28.c4734 b36 b29 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4707 b29 b36 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4896 b29 b36 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5085 b29 b36 b43
  have b85 : ¬ v 85 := u5x1 (d9700 v h) b36 b29 b43 b70
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g34.c6436 b4 b71 b78 b85

theorem d9927 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 42 ∨ ¬ v 82 ∨ v 78 ∨ ¬ v 55 ∨ v 40 ∨ v 29 ∨ v 62 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u4x3 h.g17.c3269 (neg2 b82) b33 b62
  have b35 : v 35 := u4x3 h.g17.c3270 (neg2 b82) b33 b62
  have b69 : v 69 := u4x3 h.g17.c3268 (neg2 b82) b33 b62
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b89 : ¬ v 89 := u5x4 h.g41.c7538 (neg2 b69) b40 b33 (neg2 b82)
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  exact u4x4 h.g44.c7819 (neg2 b55) b41 b75 b89

theorem d9928 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 28 ∨ ¬ v 33 ∨ v 78 ∨ v 22 ∨ v 50 ∨ ¬ v 47 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b48 : v 48 := u4x2 h.g23.c4014 b43 b50 b49
  have b85 : ¬ v 85 := u5x0 h.g14.c2863 b22 b26 b63 b70
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u4x4 h.g42.c7588 b6 b34 b78 b85

theorem d9929 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 42 ∨ v 22 ∨ ¬ v 55 ∨ v 50 ∨ ¬ v 53 ∨ v 7 ∨ v 40 ∨ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b82 : v 82 := u5x3 h.g28.c4674 (neg2 b53) b22 b29 b43
  have b33 : v 33 := u10x0 (d9927 v h) (neg2 b42) (neg2 b82) b78 (neg2 b55) b40 b29 b62 b6 b70
  have b35 : ¬ v 35 := u10x0 (d9928 v h) (neg2 b28) (neg2 b33) b78 b22 b50 (neg2 b47) b43 b6 b70
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b34 : v 34 := u4x2 h.g15.c3042 b29 b50 b35
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b27 : v 27 := u5x3 h.g14.c2869 (neg2 b85) b22 b26 b70
  have b63 : v 63 := u5x3 h.g14.c2854 (neg2 b85) b22 (neg2 b53) b70
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b69 : v 69 := u4x3 h.g14.c2782 (neg2 b82) b26 b62
  have b41 : ¬ v 41 := u4x1 h.g3.c357 (neg2 b27) (neg2 b28) (neg2 b42)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b75 : ¬ v 75 := u4x2 h.g41.c7531 (neg2 b69) b40 b91
  exact u5x5 h.g44.c7818 (neg2 b55) b41 b75 (neg2 b83) b48

theorem d9930 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 22 ∨ ¬ v 55 ∨ v 50 ∨ ¬ v 53 ∨ v 7 ∨ v 40 ∨ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b82 : v 82 := u5x3 h.g28.c4674 (neg2 b53) b22 b29 b43
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b33 : v 33 := u10x0 (d9927 v h) (neg2 b42) (neg2 b82) b78 (neg2 b55) b40 b29 b62 b6 b70
  have b28 : ¬ v 28 := u14x0 (d9929 v h) (neg2 b42) b22 (neg2 b55) b50 (neg2 b53) b7 b40 b29 (neg2 b47) b62 b43 b6 b70
  have b27 : v 27 := u4x2 h.g12.c2403 b22 (neg2 b53) b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2829 b28 (neg2 b53) b62
  have b26 : v 26 := u5x1 h.g14.c2775 (neg2 b82) (neg2 b53) b62 b28
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27)
  have b34 : ¬ v 34 := u4x3 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27)
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  exact u5x5 h.g44.c7887 (neg2 b64) b6 b34 b84 b48

theorem d9931 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 42 ∨ ¬ v 82 ∨ v 7 ∨ v 40 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : ¬ v 68 := u4x3 h.g17.c3269 (neg2 b82) b33 b62
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  exact u5x5 h.g24.c4126 (neg2 b71) b43 (neg2 b56) (neg2 b63) b68

theorem d9932 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 33 ∨ v 42 ∨ v 78 ∨ v 22 ∨ ¬ v 81 ∨ v 7 ∨ v 40 ∨ ¬ v 47 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b35 : ¬ v 35 := u10x0 (d9928 v h) (neg2 b28) (neg2 b33) b78 b22 b50 (neg2 b47) b43 b6 b70
  have b49 : v 49 := u4x3 h.g46.c8082 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b63 : v 63 := u5x3 h.g14.c2854 (neg2 b85) b22 (neg2 b53) b70
  have b74 : v 74 := u4x1 h.g39.c7172 b26 b40 (neg2 b89)
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  exact u5x5 h.g37.c6907 (neg2 b64) b4 (neg2 b74) (neg2 b81) b91

theorem d9933 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 81 ∨ v 7 ∨ v 40 ∨ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b82 : v 82 := u5x3 h.g28.c4674 (neg2 b53) b22 b29 b43
  have b42 : ¬ v 42 := u13x0 (d9930 v h) b22 (neg2 b55) b50 (neg2 b53) b7 b40 b29 (neg2 b47) b62 b43 b6 b70
  have b33 : v 33 := u9x0 (d9931 v h) b42 (neg2 b82) b7 b40 b62 b43 b6 b70
  have b28 : ¬ v 28 := u13x0 (d9932 v h) (neg2 b33) b42 b78 b22 (neg2 b81) b7 b40 (neg2 b47) b43 b6 b70 b4
  have b60 : ¬ v 60 := u4x2 h.g12.c2400 b22 (neg2 b53) b28
  have b27 : v 27 := u4x2 h.g12.c2403 b22 (neg2 b53) b28
  have b25 : v 25 := u5x1 h.g13.c2748 (neg2 b81) (neg2 b53) b62 b28
  have b26 : v 26 := u5x1 h.g14.c2775 (neg2 b82) (neg2 b53) b62 b28
  have b39 : v 39 := u4x0 h.g20.c3621 b40 b60 b42
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27)
  have b34 : ¬ v 34 := u4x3 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27)
  have b41 : ¬ v 41 := u4x3 h.g3.c353 (neg2 b25) (neg2 b39) (neg2 b27)
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  exact u5x5 h.g44.c7893 (neg2 b64) b6 b34 b41 b48

theorem d9934 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 89 ∨ v 26 ∨ ¬ v 53 ∨ v 40 ∨ v 29 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u5x0 h.g14.c2775 b26 (neg2 b53) b62 b28
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b75 : v 75 := u5x2 h.g47.c8245 (neg2 b53) b28 b82 b89
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  exact u4x4 h.g39.c7180 b26 (neg2 b75) b40 b88

theorem d9935 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 7 ∨ v 29 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9926 v h) b29 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b22 : v 22 := u11x0 (d9933 v h) (neg2 b81) b7 b40 b29 (neg2 b47) b62 b43 b6 b70 b4
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b28 : v 28 := u11x0 (d9934 v h) b89 b26 (neg2 b53) b40 b29 b62 b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28)
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b88 : v 88 := u4x3 h.g39.c7180 b26 (neg2 b75) b40
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b64 : ¬ v 64 := u5x0 h.g37.c6899 b4 b77 (neg2 b81) (neg2 b88)
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d9936 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 26 ∨ v 81 ∨ v 7 ∨ v 40 ∨ v 29 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b36 : v 36 := u6x0 (d9926 v h) b29 b62 b43 b70 b4
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b28 : v 28 := u11x0 (d9934 v h) b89 b26 (neg2 b53) b40 b29 b62 b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28)
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b82 : ¬ v 82 := u9x2 (d9931 v h) b33 b42 b7 b40 b62 b43 b6 b70
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  exact u4x4 h.g28.c4755 (neg2 b56) b43 b29 b82

theorem d9937 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 26 ∨ v 81 ∨ v 7 ∨ v 29 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b74 : ¬ v 74 := u5x0 h.g5.c612 b4 b54 b6 b7
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  exact u4x4 h.g39.c7165 b26 b74 b81 b88

theorem d9938 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 69 ∨ v 42 ∨ v 40 ∨ v 29 ∨ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  exact u4x4 h.g41.c7522 (neg2 b69) b40 b77 b91

theorem d9939 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9926 v h) b29 b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b81 : ¬ v 81 := u8x0 (d9935 v h) b7 b29 (neg2 b5) b62 b6 b70 (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9654 v h) b26 (neg2 b22) b70 b40 (neg2 b36)
  have b28 : v 28 := u11x0 (d9934 v h) b89 b26 (neg2 b53) b40 b29 b62 b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28)
  have b33 : v 33 := u11x0 (d9936 v h) b26 b81 b7 b40 b29 b62 b43 b6 b70 b4
  have b82 : v 82 := u9x0 (d9937 v h) b26 b81 b7 b29 b43 b6 b70 b4
  have b69 : v 69 := u4x3 h.g14.c2782 (neg2 b82) b26 b62
  have b83 : v 83 := u7x0 (d9938 v h) (neg2 b69) b42 b40 b29 b43 b70
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b91 : v 91 := u4x3 h.g41.c7531 (neg2 b69) b40 (neg2 b75)
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  exact u4x4 h.g23.c4011 b43 b50 (neg2 b63) b49

theorem d9940 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 26 ∨ v 22 ∨ ¬ v 81 ∨ v 40 ∨ v 29 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b53 : ¬ v 53 := u5x0 h.g28.c4674 b22 b29 b82 b43
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b67 : v 67 := u4x3 h.g4.c502 b4 b53 b6
  have b74 : v 74 := u4x1 h.g39.c7171 b26 b40 b88
  have b57 : v 57 := u4x2 h.g12.c2405 b22 b26 (neg2 b67)
  exact u5x5 h.g36.c6718 (neg2 b57) b4 (neg2 b74) (neg2 b81) b90

theorem d9941 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 22 ∨ ¬ v 81 ∨ v 49 ∨ v 42 ∨ v 40 ∨ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b82 : v 82 := u10x0 (d9940 v h) b26 b22 (neg2 b81) b40 b29 b43 b6 b70 b4
  have b67 : ¬ v 67 := u4x3 h.g14.c2783 (neg2 b82) b26 b62
  have b53 : v 53 := u4x1 h.g4.c502 b4 b6 b67
  have b50 : ¬ v 50 := u4x1 h.g4.c511 b4 b6 b67
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b85 : ¬ v 85 := u5x0 h.g14.c2854 b22 (neg2 b53) b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b32 : v 32 := u4x1 h.g35.c6457 b4 (neg2 b81) b85
  have b33 : v 33 := u5x0 (d9269 v h) b40 (neg2 b82) b91 b62
  have b46 : v 46 := u5x4 h.g36.c6711 (neg2 b57) b4 b76 (neg2 b81)
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b33) (neg2 b47)

theorem d9942 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 81 ∨ v 42 ∨ ¬ v 7 ∨ v 40 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 47 ∨ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b35 : v 35 := u4x1 h.g46.c8163 b28 b42 b49
  have b74 : v 74 := u4x1 h.g46.c8145 b28 b42 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b85 : v 85 := u4x3 h.g34.c6448 b4 (neg2 b74) (neg2 b81)
  have b46 : v 46 := u4x3 h.g35.c6450 b4 (neg2 b74) (neg2 b81)
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b46) (neg2 b26) (neg2 b47)
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b55 : v 55 := u5x2 h.g13.c2739 (neg2 b81) b25 b62 b28
  exact u4x4 h.g47.c8307 (neg2 b55) b42 b75 b49

theorem d9943 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b7 : v 7 := u7x0 (d9939 v h) b29 (neg2 b5) b62 b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d9926 v h) b29 b62 b43 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b26 : ¬ v 26 := u11x0 (d9942 v h) (neg2 b81) b42 (neg2 b7) b40 b29 (neg2 b5) (neg2 b47) b62 b70 b4
  have b22 : v 22 := u13x1 (d9941 v h) b26 (neg2 b81) b49 b42 b40 b29 (neg2 b47) b62 b43 b6 b70 b4
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2838 b28 b26 b62
  have b74 : v 74 := u4x1 h.g46.c8145 b28 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  exact u5x5 h.g5.c610 (neg2 b74) b4 b54 b6 b68

theorem d9944 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u7x0 (d9939 v h) b29 (neg2 b5) b62 b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b81 : ¬ v 81 := u7x0 (d9943 v h) b29 (neg2 b5) b62 b6 b70 (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b74 : v 74 := u4x1 h.g46.c8139 b28 b81 b49
  have b82 : ¬ v 82 := u4x0 h.g14.c2784 b26 b62 b28
  have b84 : ¬ v 84 := u4x0 h.g14.c2838 b28 b26 b62
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  exact u5x5 h.g5.c610 (neg2 b74) b4 b54 b6 b68

theorem d9945 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 22 ∨ ¬ v 55 ∨ v 50 ∨ ¬ v 53 ∨ v 7 ∨ ¬ v 81 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u4x2 h.g28.c4725 (neg2 b55) b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b27 : v 27 := u5x3 h.g14.c2860 (neg2 b85) b22 (neg2 b53) b70
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  have b91 : v 91 := u5x4 h.g37.c6907 (neg2 b64) b4 (neg2 b74) (neg2 b81)
  have b42 : v 42 := u4x2 h.g45.c8063 b7 b71 (neg2 b91)
  have b78 : v 78 := u4x2 h.g45.c8057 b7 b71 (neg2 b91)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  exact u5x5 h.g13.c2667 (neg2 b78) b22 (neg2 b53) b62 b28

theorem d9946 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 40 ∨ ¬ v 36 ∨ v 22 ∨ ¬ v 55 ∨ ¬ v 53 ∨ ¬ v 81 ∨ v 33 ∨ ¬ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b32 : v 32 := u5x1 h.g16.c3243 (neg2 b81) b33 b62 b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b71 : ¬ v 71 := u5x2 h.g28.c4665 (neg2 b53) b22 b82 b43
  have b88 : ¬ v 88 := u4x3 h.g34.c6440 b4 b71 (neg2 b81)
  have b46 : v 46 := u4x3 h.g34.c6441 b4 b71 (neg2 b81)
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b60 : ¬ v 60 := u5x3 h.g14.c2857 (neg2 b85) b22 (neg2 b53) b70
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b46) (neg2 b26) (neg2 b47)
  have b67 : v 67 := u4x3 h.g20.c3610 b39 (neg2 b55) b60
  exact u5x5 h.g13.c2747 (neg2 b81) b25 (neg2 b53) b62 (neg2 b67)

theorem d9947 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ ¬ v 81 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u11x0 (d9945 v h) b22 (neg2 b55) b50 (neg2 b53) b7 (neg2 b81) b62 b43 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b35 : v 35 := u14x0 (d9946 v h) b40 (neg2 b36) b22 (neg2 b55) (neg2 b53) (neg2 b81) b33 (neg2 b29) (neg2 b47) b62 b43 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b82 : ¬ v 82 := u9x2 (d9931 v h) b33 b42 b7 b40 b62 b43 b6 b70
  have b71 : ¬ v 71 := u5x2 h.g28.c4665 (neg2 b53) b22 b82 b43
  have b75 : v 75 := u5x2 h.g28.c4656 (neg2 b53) b22 b82 b43
  have b46 : v 46 := u4x3 h.g34.c6441 b4 b71 (neg2 b81)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  exact u5x5 h.g16.c3244 (neg2 b81) b32 b33 (neg2 b61) b69

theorem d9948 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 26 ∨ ¬ v 22 ∨ v 7 ∨ ¬ v 81 ∨ v 33 ∨ ¬ v 29 ∨ ¬ v 47 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u6x0 (d9635 v h) b26 (neg2 b22) b33 (neg2 b29) b70
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b71 : ¬ v 71 := u4x2 h.g28.c4725 (neg2 b55) b36 b43
  have b88 : ¬ v 88 := u4x3 h.g34.c6440 b4 b71 (neg2 b81)
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b40 : v 40 := u4x2 h.g39.c7189 b26 b33 b88
  have b82 : ¬ v 82 := u4x2 h.g39.c7186 b26 b33 b88
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b27 : v 27 := u5x1 h.g43.c7770 (neg2 b53) (neg2 b76) b82 b48
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b34 : v 34 := u5x1 h.g43.c7795 (neg2 b54) (neg2 b76) b82 b89
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27) (neg2 b34)

theorem d9949 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 81 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b22 : v 22 := u8x0 (d9947 v h) b7 (neg2 b81) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b36 : v 36 := u12x0 (d9948 v h) b26 (neg2 b22) b7 (neg2 b81) b33 (neg2 b29) (neg2 b47) b43 b6 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b88 : v 88 := u4x3 h.g39.c7189 b26 b33 b40
  have b32 : v 32 := u4x1 h.g35.c6458 b4 (neg2 b81) (neg2 b88)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  exact u8x8 (d9586 v h) b70 b26 b25 (neg2 b22) (neg2 b88) b40 b39 (neg2 b36)

theorem d9950 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 90 ∨ v 54 ∨ v 84 ∨ v 49 ∨ ¬ v 81 ∨ v 33 ∨ v 43 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u5x4 h.g5.c610 (neg2 b74) b4 b54 b6
  have b57 : ¬ v 57 := u5x0 h.g36.c6718 b4 (neg2 b74) (neg2 b81) b90
  have b89 : ¬ v 89 := u4x3 h.g41.c7508 (neg2 b68) b33 b84
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  exact u5x5 h.g35.c6529 (neg2 b50) b4 (neg2 b74) (neg2 b81) b89

theorem d9951 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u7x0 (d9949 v h) (neg2 b81) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b22 : ¬ v 22 := u7x0 (d9909 v h) (neg2 b81) (neg2 b5) (neg2 b29) (neg2 b7) b62 (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b74 : ¬ v 74 := u10x0 (d9950 v h) b90 b54 b84 b49 (neg2 b81) b33 b43 b6 b4
  have b36 : v 36 := u4x2 h.g27.c4554 b22 b74 b43
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d9952 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 40 ∨ v 36 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ v 7 ∨ v 81 ∨ v 33 ∨ ¬ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g35.c6452 b4 (neg2 b74) (neg2 b88)
  have b69 : v 69 := u5x4 h.g13.c2674 (neg2 b78) b22 b26 b62
  have b67 : ¬ v 67 := u5x4 h.g13.c2666 (neg2 b78) b22 (neg2 b53) b62
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b48 : v 48 := u4x2 h.g23.c4102 b46 (neg2 b56) b67
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9953 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 36 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ v 7 ∨ v 81 ∨ v 33 ∨ ¬ v 47 ∨ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b26 : v 26 := u14x0 (d9952 v h) (neg2 b40) b36 (neg2 b74) b71 b22 b7 b81 b33 (neg2 b47) b62 b6 b70 b4
  have b42 : v 42 := u10x0 (d9905 v h) b71 b22 (neg2 b26) b36 (neg2 b40) b50 (neg2 b53) b7 b70
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  exact u5x5 h.g13.c2667 (neg2 b78) b22 (neg2 b53) b62 b28

theorem d9954 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 40 ∨ v 36 ∨ v 22 ∨ v 7 ∨ v 81 ∨ v 33 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4557 b22 b81 b43
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b69 : v 69 := u5x4 h.g13.c2674 (neg2 b78) b22 b26 b62
  have b49 : v 49 := u5x4 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b62
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b57 : v 57 := u4x2 h.g19.c3539 b36 b40 (neg2 b69)
  have b41 : v 41 := u4x2 h.g19.c3545 b36 b40 (neg2 b69)
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b83 : v 83 := u5x3 h.g48.c8363 (neg2 b57) b7 (neg2 b77) (neg2 b91)
  have b42 : v 42 := u5x3 h.g48.c8369 (neg2 b57) b7 (neg2 b77) (neg2 b91)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  exact u4x4 h.g42.c7575 b6 b71 (neg2 b83) b48

theorem d9955 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 26 ∨ v 71 ∨ v 22 ∨ ¬ v 53 ∨ ¬ v 47 ∨ v 62 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u5x0 h.g13.c2667 b22 (neg2 b53) b62 b28
  have b27 : v 27 := u4x2 h.g12.c2403 b22 (neg2 b53) b28
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d9956 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 22 ∨ v 7 ∨ v 81 ∨ v 33 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u4x1 h.g27.c4548 b22 b81 b43
  have b71 : ¬ v 71 := u4x1 h.g27.c4557 b22 b81 b43
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b40 : ¬ v 40 := u13x0 (d9953 v h) b36 (neg2 b74) b71 b22 b7 b81 b33 (neg2 b47) b62 b6 b70 b4
  have b26 : v 26 := u12x0 (d9954 v h) b40 b36 b22 b7 b81 b33 b62 b43 b6 b70 b4
  have b28 : v 28 := u8x0 (d9955 v h) (neg2 b26) b71 b22 (neg2 b53) (neg2 b47) b62 b6
  have b49 : ¬ v 49 := u4x3 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b69 : v 69 := u5x4 h.g13.c2665 (neg2 b78) b22 (neg2 b53) b62
  have b56 : ¬ v 56 := u5x2 h.g25.c4314 (neg2 b78) b43 b62 b49
  have b91 : v 91 := u5x4 h.g41.c7534 (neg2 b69) b40 b33 b84
  exact u5x5 h.g8.c1069 (neg2 b91) b7 b56 b6 b70

end Cached8101.SevenCore
