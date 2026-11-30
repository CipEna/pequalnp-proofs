import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenInput

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8542 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 28 ∨ ¬ v 7 ∨ ¬ v 83 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 h.g42.c7583 (neg2 b76) (neg2 b83) (neg2 b90)
  have b27 : v 27 := u4x0 h.g43.c7664 (neg2 b76) (neg2 b83) (neg2 b90)
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d8581 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 4 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x3 h.g0.c54 (neg2 b3) (neg2 b24) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g0.c55 (neg2 b3) (neg2 b24) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b3) (neg2 b24) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c57 (neg2 b3) (neg2 b24) (neg2 b7)
  exact u5x5 h.g14.c2952 (neg2 b88) b25 b26 b27 b28

theorem d8583 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 80 ∨ ¬ v 89 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u4x0 h.g38.c7139 b73 b80 (neg2 b89)
  have b20 : v 20 := u4x0 h.g42.c7625 b73 b80 (neg2 b90)
  exact u4x4 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6) (neg2 b20)

theorem d8590 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 1 ∨ v 57 ∨ v 75 ∨ ¬ v 71 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u5x0 h.g30.c4967 b1 (neg2 b71) b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  exact u5x5 h.g27.c4580 (neg2 b50) b1 b75 b36 (neg2 b85)

theorem d8595 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 6 ∨ ¬ v 71 ∨ ¬ v 83 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b62 : ¬ v 62 := u4x0 h.g30.c4913 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  exact u5x5 h.g6.c847 (neg2 b83) b6 b55 b62 b69

theorem d8596 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 89 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u4x0 h.g38.c7139 b73 b80 (neg2 b89)
  have b20 : v 20 := u4x0 h.g42.c7625 b73 b80 (neg2 b90)
  exact u4x4 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b20) (neg2 b34)

theorem d8664 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 35 ∨ v 83 ∨ ¬ v 84 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : ¬ v 55 := u5x0 h.g47.c8321 b42 b35 (neg2 b84) (neg2 b91)
  have b62 : ¬ v 62 := u5x0 h.g49.c8507 b42 b35 b83 (neg2 b91)
  exact u4x4 h.g17.c3306 (neg2 b84) b35 b55 b62

theorem d8665 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 42 ∨ ¬ v 21 ∨ ¬ v 28 ∨ v 74 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : ¬ v 22 := u4x1 h.g2.c237 (neg2 b15) (neg2 b21) (neg2 b28)
  have b36 : ¬ v 36 := u4x1 h.g2.c279 (neg2 b15) (neg2 b21) (neg2 b42)
  exact u4x4 h.g27.c4553 b22 b74 b36 (neg2 b85)

theorem d8725 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 14 ∨ ¬ v 42 ∨ ¬ v 28 ∨ v 81 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u4x0 h.g33.c5852 (neg2 b73) b81 (neg2 b87)
  have b10 : ¬ v 10 := u4x0 h.g1.c162 (neg2 b24) (neg2 b14) (neg2 b28)
  have b38 : ¬ v 38 := u4x1 h.g3.c351 (neg2 b24) (neg2 b28) (neg2 b42)
  exact u4x4 h.g33.c5831 b10 (neg2 b73) b38 (neg2 b87)

theorem d8741 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 4 ∨ ¬ v 11 ∨ v 35 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u4x0 h.g46.c8081 b35 b42 (neg2 b91)
  have b14 : v 14 := u4x0 h.g46.c8108 b35 b42 (neg2 b91)
  exact u4x4 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7) (neg2 b14)

theorem d8748 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 71 ∨ v 4 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u5x0 h.g31.c5096 b36 (neg2 b71) b84 (neg2 b85)
  have b62 : ¬ v 62 := u4x0 h.g30.c4913 b36 (neg2 b71) (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  exact u5x5 h.g6.c793 (neg2 b81) b4 b55 b62 b69

theorem d8756 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 62 ∨ v 55 ∨ ¬ v 72 ∨ ¬ v 2 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u5x0 h.g32.c5744 b37 (neg2 b72) b84 (neg2 b86)
  have b16 : v 16 := u4x0 h.g31.c5183 (neg2 b72) b37 (neg2 b86)
  have b18 : v 18 := u5x1 h.g11.c2089 (neg2 b81) b55 b62 b69
  have b4 : v 4 := u5x1 h.g6.c793 (neg2 b81) b55 b62 b69
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b4) (neg2 b18)

theorem d8810 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 72 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u5x1 h.g9.c1198 (neg2 b72) b54 b61 b68
  have b16 : v 16 := u5x1 h.g10.c1846 (neg2 b72) b54 b61 b68
  exact u4x4 h.g1.c134 (neg2 b9) (neg2 b16) (neg2 b11) (neg2 b18)

theorem d8821 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 2 ∨ ¬ v 72 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x0 h.g32.c5372 b37 (neg2 b72) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 h.g32.c5561 b37 (neg2 b72) (neg2 b86)
  exact u8x8 (d8756 v h) b37 b62 b55 (neg2 b72) (neg2 b2) (neg2 b81) b84 (neg2 b86)

theorem d8822 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 15 ∨ v 29 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 h.g30.c4922 b36 b29 (neg2 b85)
  have b69 : ¬ v 69 := u5x0 h.g31.c5105 b36 b29 b84 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4517 b29 b36 (neg2 b85)
  have b11 : v 11 := u5x1 h.g9.c1441 (neg2 b81) b55 b62 b69
  have b18 : v 18 := u5x1 h.g11.c2089 (neg2 b81) b55 b62 b69
  exact u4x4 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b11) (neg2 b18)

theorem d8831 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 73 ∨ v 10 ∨ v 68 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  exact u5x5 h.g9.c1225 (neg2 b73) b10 b54 b61 b68

theorem d8840 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 72 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u4x0 h.g31.c5156 (neg2 b72) b37 (neg2 b86)
  exact u6x6 (d8821 v h) b37 (neg2 b2) (neg2 b72) (neg2 b81) b84 (neg2 b86)

theorem d8863 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 36 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 85 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  exact u6x6 (d8748 v h) b36 (neg2 b71) b4 (neg2 b81) b84 (neg2 b85)

theorem d8864 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 36 ∨ ¬ v 29 ∨ ¬ v 81 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 h.g30.c4913 b36 (neg2 b71) (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u5x0 h.g31.c5096 b36 (neg2 b71) b84 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4535 (neg2 b71) b36 (neg2 b85)
  have b32 : v 32 := u5x1 h.g16.c3223 (neg2 b81) b55 b62 b69
  have b18 : v 18 := u5x1 h.g11.c2089 (neg2 b81) b55 b62 b69
  exact u4x4 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b18) (neg2 b32)

theorem d8877 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b32 : v 32 := u4x1 h.g37.c7022 (neg2 b68) b84 (neg2 b88)
  have b33 : v 33 := u4x1 h.g41.c7508 (neg2 b68) b84 (neg2 b89)
  have b5 : v 5 := u5x1 h.g40.c7391 (neg2 b64) (neg2 b75) b84 (neg2 b89)
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d8880 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 76 ∨ ¬ v 89 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g42.c7553 b47 (neg2 b75) b84 (neg2 b89)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b46 : v 46 := u5x1 h.g37.c6872 (neg2 b63) b76 (neg2 b81) (neg2 b88)
  have b43 : v 43 := u5x1 h.g30.c4931 (neg2 b63) b76 b36 (neg2 b85)
  have b32 : v 32 := u4x1 h.g37.c7022 (neg2 b68) b84 (neg2 b88)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32) (neg2 b46)

theorem d8881 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 47 ∨ v 76 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b46 : v 46 := u5x1 h.g37.c6872 (neg2 b63) b76 (neg2 b81) (neg2 b88)
  have b43 : v 43 := u5x1 h.g30.c4931 (neg2 b63) b76 b36 (neg2 b85)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u5x5 h.g36.c6674 (neg2 b55) b39 b32 (neg2 b81) (neg2 b88)

theorem d8882 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 70 ∨ ¬ v 47 ∨ ¬ v 75 ∨ v 84 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : v 11 := u4x0 h.g35.c6485 b32 (neg2 b81) (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b46 : v 46 := u5x1 h.g38.c7076 (neg2 b70) b32 b84 (neg2 b88)
  have b12 : ¬ v 12 := u4x2 h.g2.c226 (neg2 b11) (neg2 b46) (neg2 b47)
  exact u5x5 h.g9.c1279 (neg2 b75) b12 b54 b61 b68

theorem d8883 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 40 ∨ ¬ v 89 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b62 : ¬ v 62 := u4x0 h.g29.c4904 b36 b76 (neg2 b85)
  have b47 : v 47 := u9x0 (d8880 v h) b76 (neg2 b89) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u9x0 (d8881 v h) (neg2 b47) b76 (neg2 b40) (neg2 b55) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u5x4 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63
  have b69 : ¬ v 69 := u5x4 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63
  have b32 : v 32 := u7x0 (d8882 v h) (neg2 b70) (neg2 b47) (neg2 b75) b84 (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b5 : v 5 := u5x1 h.g40.c7391 (neg2 b64) (neg2 b75) b84 (neg2 b89)
  have b56 : v 56 := u5x2 h.g7.c902 (neg2 b85) b1 b63 (neg2 b64)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u5x5 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62 b69

theorem d8884 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 89 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b48 : v 48 := u4x1 h.g45.c8040 (neg2 b70) (neg2 b76) b84
  have b32 : v 32 := u7x0 (d8882 v h) (neg2 b70) (neg2 b47) (neg2 b75) b84 (neg2 b81) (neg2 b88)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7091 b71 b40 (neg2 b89)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b61 : ¬ v 61 := u5x0 h.g40.c7316 b33 (neg2 b75) b40 (neg2 b89)
  exact u4x4 h.g21.c3754 (neg2 b75) b40 b61 b68

theorem d8885 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 32 ∨ ¬ v 89 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 4 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 h.g38.c7091 b71 b40 (neg2 b89)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b61 : ¬ v 61 := u5x0 h.g40.c7316 b33 (neg2 b75) b40 (neg2 b89)
  exact u4x4 h.g21.c3754 (neg2 b75) b40 b61 b68

theorem d8886 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 48 ∨ ¬ v 40 ∨ v 1 ∨ ¬ v 32 ∨ v 70 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 89 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  exact u4x4 h.g25.c4264 (neg2 b76) b48 (neg2 b56) b68

theorem d8887 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 70 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 55 ∨ v 84 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u5x0 h.g40.c7391 b5 (neg2 b75) b84 (neg2 b89)
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d8888 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 76 ∨ ¬ v 89 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u9x0 (d8877 v h) (neg2 b76) (neg2 b89) (neg2 b75) (neg2 b55) (neg2 b4) b84 b36 (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u11x0 (d8884 v h) (neg2 b47) (neg2 b41) (neg2 b76) (neg2 b89) (neg2 b75) b71 (neg2 b4) b84 (neg2 b81) (neg2 b88)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b5 : v 5 := u7x0 (d8887 v h) b70 (neg2 b89) (neg2 b75) (neg2 b55) b84 b36
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b32 : v 32 := u5x2 h.g37.c6890 (neg2 b63) b46 (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b40 : v 40 := u7x0 (d8885 v h) (neg2 b32) (neg2 b89) (neg2 b75) b71 (neg2 b4) b84
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  exact u12x12 (d8886 v h) (neg2 b5) b48 (neg2 b40) b1 (neg2 b32) b70 (neg2 b41) (neg2 b76) (neg2 b89) (neg2 b4) b84 (neg2 b85)

theorem d8889 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u5x0 h.g42.c7553 b47 (neg2 b75) b84 (neg2 b89)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b5 : v 5 := u7x0 (d8887 v h) b70 (neg2 b89) (neg2 b75) (neg2 b55) b84 b36
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b32 : v 32 := u4x1 h.g37.c7022 (neg2 b68) b84 (neg2 b88)
  have b33 : v 33 := u4x1 h.g41.c7508 (neg2 b68) b84 (neg2 b89)
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d8890 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b47 : v 47 := u8x0 (d8889 v h) (neg2 b89) (neg2 b55) (neg2 b4) b84 b36 (neg2 b88) (neg2 b85)
  have b76 : ¬ v 76 := u9x1 (d8888 v h) (neg2 b47) (neg2 b89) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u9x1 (d8883 v h) b76 (neg2 b89) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b5 : v 5 := u4x0 h.g38.c7091 b71 b40 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7127 (neg2 b75) b40 (neg2 b89)
  have b32 : ¬ v 32 := u7x1 (d8885 v h) b40 (neg2 b89) (neg2 b75) b71 (neg2 b4) b84
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b4) (neg2 b5) (neg2 b12)
  exact u4x4 h.g35.c6485 b11 b32 (neg2 b81) (neg2 b88)

theorem d8891 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 89 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : v 11 := u4x0 h.g35.c6485 b32 (neg2 b81) (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6646 b32 (neg2 b81) b89
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b39 : v 39 := u5x1 h.g36.c6673 (neg2 b55) b32 (neg2 b81) b89
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  have b40 : v 40 := u5x1 h.g20.c3736 (neg2 b75) b54 b61 b68
  exact u4x4 h.g1.c205 (neg2 b11) (neg2 b39) (neg2 b12) (neg2 b40)

theorem d8892 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 9 ∨ v 5 ∨ v 33 ∨ ¬ v 72 ∨ ¬ v 11 ∨ ¬ v 32 ∨ v 89 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b57 : ¬ v 57 := u4x2 h.g5.c652 (neg2 b75) b5 b68
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b54 : v 54 := u5x2 h.g9.c1204 (neg2 b72) b9 b13 b68
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d8893 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 32 ∨ v 89 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b72 : v 72 := u4x1 h.g27.c4499 b8 b36 (neg2 b85)
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g1.c184 (neg2 b11) (neg2 b32) (neg2 b12)
  have b5 : ¬ v 5 := u4x2 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b12)
  have b9 : ¬ v 9 := u4x0 h.g1.c198 (neg2 b37) (neg2 b12) (neg2 b40)
  have b68 : v 68 := u12x0 (d8892 v h) b9 b5 b33 (neg2 b72) (neg2 b11) (neg2 b32) b89 (neg2 b75) (neg2 b55) (neg2 b4) b36
  have b47 : v 47 := u4x3 h.g41.c7509 (neg2 b68) b33 b84
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b30 : v 30 := u4x1 h.g32.c5727 (neg2 b68) b84 b44
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3829 (neg2 b85) b36 (neg2 b55) b70
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c388 (neg2 b30) (neg2 b37) (neg2 b41)
  have b83 : v 83 := u4x3 h.g32.c5583 (neg2 b63) b44 (neg2 b72)
  exact u5x5 h.g17.c3296 (neg2 b83) b34 b33 b62 (neg2 b68)

theorem d8894 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 68 ∨ ¬ v 37 ∨ ¬ v 72 ∨ ¬ v 40 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u4x3 h.g41.c7509 (neg2 b68) b33 b84
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b30 : v 30 := u4x1 h.g32.c5727 (neg2 b68) b84 b44
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3829 (neg2 b85) b36 (neg2 b55) b70
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b34 : ¬ v 34 := u4x2 h.g3.c388 (neg2 b30) (neg2 b37) (neg2 b41)
  have b83 : v 83 := u4x3 h.g32.c5583 (neg2 b63) b44 (neg2 b72)
  exact u5x5 h.g17.c3296 (neg2 b83) b34 b33 b62 (neg2 b68)

theorem d8895 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 47 ∨ v 1 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b64 : ¬ v 64 := u5x0 h.g40.c7392 b5 (neg2 b75) b84 b47
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d8896 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 37 ∨ ¬ v 72 ∨ ¬ v 40 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b33 : v 33 := u9x0 (d8894 v h) (neg2 b68) (neg2 b37) (neg2 b72) (neg2 b40) (neg2 b55) b84 b36 (neg2 b85)
  have b30 : ¬ v 30 := u4x0 h.g3.c387 (neg2 b37) (neg2 b33) (neg2 b40)
  have b44 : v 44 := u4x3 h.g32.c5727 (neg2 b68) b30 b84
  have b47 : ¬ v 47 := u4x3 h.g4.c429 (neg2 b37) (neg2 b44) (neg2 b40)
  have b5 : v 5 := u7x0 (d8895 v h) b47 b1 (neg2 b55) b84 b36 (neg2 b85)
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d8897 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 32 ∨ v 89 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b72 : v 72 := u4x1 h.g27.c4499 b8 b36 (neg2 b85)
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  have b12 : ¬ v 12 := u10x0 (d8893 v h) (neg2 b11) (neg2 b40) (neg2 b32) b89 (neg2 b55) (neg2 b4) b84 b36 (neg2 b85)
  have b68 : ¬ v 68 := u10x0 (d8896 v h) (neg2 b37) (neg2 b72) (neg2 b40) (neg2 b32) (neg2 b55) (neg2 b4) b84 b36 (neg2 b85)
  have b61 : v 61 := u4x2 h.g9.c1297 (neg2 b75) b12 b68
  have b13 : v 13 := u4x2 h.g9.c1303 (neg2 b75) b12 b68
  have b34 : ¬ v 34 := u4x3 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b13)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b13)
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b54 : v 54 := u5x2 h.g5.c556 (neg2 b72) b2 b6 b68
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b83 : ¬ v 83 := u4x2 h.g43.c7807 (neg2 b54) b34 b89
  have b69 : v 69 := u5x4 h.g17.c3262 (neg2 b82) b33 (neg2 b54) (neg2 b61)
  have b86 : v 86 := u4x3 h.g38.c7132 b12 b33 (neg2 b82)
  have b57 : ¬ v 57 := u5x0 h.g32.c5420 b2 (neg2 b72) b83 (neg2 b86)
  exact u4x4 h.g19.c3530 b36 (neg2 b55) b57 (neg2 b69)

theorem d8898 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 2 ∨ ¬ v 37 ∨ ¬ v 72 ∨ ¬ v 40 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b44 : v 44 := u5x4 h.g32.c5610 (neg2 b64) b2 (neg2 b72) b84
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g4.c429 (neg2 b37) (neg2 b44) (neg2 b40)
  have b63 : ¬ v 63 := u4x2 h.g24.c4245 (neg2 b75) b47 b49
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  exact u5x5 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63 b70

theorem d8899 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 68 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b63 : ¬ v 63 := u4x2 h.g24.c4243 (neg2 b75) b47 b68
  exact u5x5 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63 b70

theorem d8900 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 72 ∨ ¬ v 40 ∨ v 1 ∨ v 89 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b57 : v 57 := u9x0 (d8898 v h) b2 (neg2 b37) (neg2 b72) (neg2 b40) (neg2 b55) b84 b36 (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b41 : v 41 := u4x1 h.g44.c7828 (neg2 b55) (neg2 b76) b89
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b83 : v 83 := u5x3 h.g32.c5421 (neg2 b57) b2 (neg2 b72) b44
  exact u4x4 h.g42.c7575 b6 b71 (neg2 b83) b48

theorem d8901 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b89 : ¬ v 89 := u7x0 (d8890 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d8891 v h) b89 (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b11 : ¬ v 11 := u9x0 (d8897 v h) (neg2 b40) (neg2 b32) b89 (neg2 b55) (neg2 b4) b84 b36 (neg2 b85)
  have b72 : v 72 := u4x1 h.g35.c6467 b11 (neg2 b81) (neg2 b88)
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  have b68 : ¬ v 68 := u10x0 (d8896 v h) (neg2 b37) (neg2 b72) (neg2 b40) (neg2 b32) (neg2 b55) (neg2 b4) b84 b36 (neg2 b85)
  have b47 : v 47 := u6x0 (d8899 v h) b68 (neg2 b55) b84 b36 (neg2 b85)
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b5 : ¬ v 5 := u10x0 (d8900 v h) (neg2 b47) (neg2 b72) (neg2 b40) b1 b89 (neg2 b55) b84 b36 (neg2 b85)
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  exact u9x9 (d8898 v h) b57 b2 (neg2 b37) (neg2 b72) (neg2 b40) (neg2 b55) b84 b36 (neg2 b85)

theorem d8902 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 40 ∨ ¬ v 32 ∨ v 89 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  have b41 : v 41 := u4x2 h.g21.c3760 (neg2 b75) b40 b68
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b57 : ¬ v 57 := u4x2 h.g5.c652 (neg2 b75) b5 b68
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b42 : v 42 := u4x3 h.g19.c3540 b36 b40 b57
  have b82 : ¬ v 82 := u4x0 h.g6.c839 b5 b62 (neg2 b64)
  have b63 : v 63 := u5x3 h.g7.c920 (neg2 b85) b1 b5 (neg2 b64)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b44 : v 44 := u5x4 h.g32.c5610 (neg2 b64) b2 (neg2 b72) b84
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  exact u5x5 h.g25.c4279 (neg2 b77) b49 b54 (neg2 b63) b68

theorem d8903 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 47 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : ¬ v 40 := u7x0 (d8901 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b89 : ¬ v 89 := u7x0 (d8890 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d8891 v h) b89 (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b56 : ¬ v 56 := u5x2 h.g26.c4393 (neg2 b81) b46 b62 b69
  have b6 : v 6 := u5x3 h.g7.c908 (neg2 b85) b1 b56 (neg2 b64)
  have b63 : v 63 := u5x3 h.g7.c902 (neg2 b85) b1 b56 (neg2 b64)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b76 : v 76 := u5x2 h.g37.c6872 (neg2 b63) b46 (neg2 b81) (neg2 b88)
  have b70 : v 70 := u5x4 h.g18.c3487 (neg2 b90) b34 b33 (neg2 b61)
  exact u5x5 h.g45.c8039 (neg2 b70) b48 (neg2 b76) b84 (neg2 b90)

theorem d8904 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 47 ∨ ¬ v 32 ∨ ¬ v 4 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b70 : v 70 := u5x4 h.g18.c3487 (neg2 b90) b34 b33 (neg2 b61)
  exact u5x5 h.g45.c8039 (neg2 b70) b48 (neg2 b76) b84 (neg2 b90)

theorem d8905 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 76 ∨ ¬ v 41 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u4x1 h.g45.c8040 (neg2 b70) (neg2 b76) b84
  have b44 : v 44 := u4x1 h.g32.c5772 (neg2 b70) (neg2 b72) b84
  exact u4x4 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b41) (neg2 b48)

theorem d8906 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 47 ∨ ¬ v 72 ∨ ¬ v 37 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : ¬ v 40 := u7x0 (d8901 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b89 : ¬ v 89 := u7x0 (d8890 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d8891 v h) b89 (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b41 : v 41 := u4x2 h.g21.c3760 (neg2 b75) b40 b68
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  have b5 : v 5 := u12x0 (d8902 v h) b68 (neg2 b72) (neg2 b37) b40 (neg2 b32) b89 (neg2 b55) (neg2 b4) b84 b36 (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b57 : v 57 := u11x0 (d8903 v h) (neg2 b5) b62 (neg2 b61) (neg2 b47) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b6 : ¬ v 6 := u9x0 (d8904 v h) (neg2 b76) (neg2 b90) (neg2 b5) (neg2 b61) (neg2 b47) (neg2 b32) (neg2 b4) b84
  have b64 : ¬ v 64 := u5x0 h.g44.c7877 b6 (neg2 b76) b84 (neg2 b90)
  have b50 : ¬ v 50 := u5x2 h.g5.c670 (neg2 b76) b6 (neg2 b57) b68
  have b70 : ¬ v 70 := u6x0 (d8905 v h) (neg2 b76) (neg2 b41) (neg2 b72) (neg2 b37) b84
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b34 : v 34 := u5x1 h.g18.c3487 (neg2 b90) b33 (neg2 b61) b70
  have b43 : v 43 := u4x0 h.g23.c4009 b50 (neg2 b63) b64
  have b48 : v 48 := u5x1 h.g25.c4261 (neg2 b76) (neg2 b56) (neg2 b63) b68
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d8907 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 68 ∨ ¬ v 47 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 40 ∨ ¬ v 32 ∨ v 89 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b41 : v 41 := u4x1 h.g44.c7828 (neg2 b55) (neg2 b76) b89
  have b70 : ¬ v 70 := u6x0 (d8905 v h) (neg2 b76) (neg2 b41) (neg2 b72) (neg2 b37) b84
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3829 (neg2 b85) b36 (neg2 b55) b70
  have b5 : v 5 := u5x2 h.g7.c922 (neg2 b85) b1 (neg2 b57) b70
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b69 : v 69 := u5x4 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62
  have b49 : v 49 := u4x3 h.g23.c4101 b46 (neg2 b56) (neg2 b63)
  have b91 : v 91 := u5x4 h.g41.c7504 (neg2 b68) b33 (neg2 b75) b40
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b61 : v 61 := u5x3 h.g21.c3746 (neg2 b75) b40 (neg2 b55) (neg2 b69)
  have b35 : v 35 := u4x1 h.g19.c3516 (neg2 b91) b33 (neg2 b61)
  have b44 : v 44 := u5x1 h.g32.c5392 (neg2 b56) (neg2 b72) b82 b89
  have b30 : v 30 := u4x0 h.g15.c3083 b33 (neg2 b61) (neg2 b68)
  exact u4x4 h.g3.c410 (neg2 b30) (neg2 b44) (neg2 b35) (neg2 b49)

theorem d8909 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ v 69 ∨ ¬ v 64 ∨ ¬ v 68 ∨ ¬ v 47 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b56 : ¬ v 56 := u5x2 h.g26.c4393 (neg2 b81) b46 b62 b69
  have b6 : v 6 := u5x3 h.g7.c908 (neg2 b85) b1 b56 (neg2 b64)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  exact u4x4 h.g45.c7995 (neg2 b68) b34 b84 b48

theorem d8910 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 42 ∨ v 69 ∨ ¬ v 64 ∨ ¬ v 68 ∨ ¬ v 47 ∨ v 40 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u5x3 h.g22.c3841 (neg2 b85) b36 b40 b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3829 (neg2 b85) b36 (neg2 b55) b70
  have b5 : ¬ v 5 := u12x0 (d8909 v h) b62 b69 (neg2 b64) (neg2 b68) (neg2 b47) b1 (neg2 b32) (neg2 b4) b84 (neg2 b81) (neg2 b85)
  have b6 : v 6 := u5x3 h.g7.c926 (neg2 b85) b1 b5 (neg2 b64)
  have b91 : v 91 := u5x4 h.g40.c7396 (neg2 b64) b5 (neg2 b75) b40
  have b78 : ¬ v 78 := u5x0 h.g6.c731 b1 b5 b62 (neg2 b64)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  exact u4x4 h.g45.c8057 b7 b71 b78 (neg2 b91)

theorem d8911 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 49 ∨ ¬ v 70 ∨ ¬ v 77 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 40 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : v 6 := u5x3 h.g7.c926 (neg2 b85) b1 b5 (neg2 b64)
  have b91 : v 91 := u5x4 h.g40.c7396 (neg2 b64) b5 (neg2 b75) b40
  have b63 : v 63 := u5x3 h.g7.c920 (neg2 b85) b1 b5 (neg2 b64)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b83 : v 83 := u5x3 h.g49.c8525 (neg2 b63) b49 (neg2 b77) (neg2 b91)
  have b54 : v 54 := u5x2 h.g25.c4280 (neg2 b77) b49 (neg2 b63) (neg2 b70)
  exact u4x4 h.g17.c3293 (neg2 b83) b34 (neg2 b54) (neg2 b68)

theorem d8912 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 72 ∨ ¬ v 37 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u7x0 (d8901 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b89 : ¬ v 89 := u7x0 (d8890 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d8891 v h) b89 (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b68 : v 68 := u10x0 (d8906 v h) (neg2 b47) (neg2 b72) (neg2 b37) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b57 : ¬ v 57 := u14x0 (d8907 v h) (neg2 b68) (neg2 b47) (neg2 b72) (neg2 b37) b40 (neg2 b32) b89 (neg2 b55) (neg2 b4) b84 (neg2 b81) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b42 : v 42 := u4x3 h.g19.c3540 b36 b40 b57
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b70 : v 70 := u14x0 (d8910 v h) (neg2 b42) b69 (neg2 b64) (neg2 b68) (neg2 b47) b40 (neg2 b32) (neg2 b55) (neg2 b4) b84 (neg2 b81) b36 (neg2 b85)
  have b44 : v 44 := u4x1 h.g32.c5772 (neg2 b70) (neg2 b72) b84
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b5 : v 5 := u12x0 (d8911 v h) b49 (neg2 b70) (neg2 b77) (neg2 b64) (neg2 b68) b40 b1 (neg2 b32) (neg2 b75) (neg2 b4) (neg2 b85)
  have b62 : v 62 := u12x1 (d8909 v h) (neg2 b5) b69 (neg2 b64) (neg2 b68) (neg2 b47) b1 (neg2 b32) (neg2 b4) b84 (neg2 b81) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b41 : v 41 := u4x1 h.g44.c7828 (neg2 b55) (neg2 b76) b89
  exact u6x6 (d8905 v h) (neg2 b70) (neg2 b76) (neg2 b41) (neg2 b72) (neg2 b37) b84

theorem d8913 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 40 ∨ ¬ v 55 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b63 : ¬ v 63 := u4x0 h.g40.c7371 b47 (neg2 b75) b40
  exact u5x5 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63 b70

theorem d8914 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : v 11 := u4x0 h.g35.c6467 b72 (neg2 b81) (neg2 b88)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  exact u4x4 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b11) (neg2 b32)

theorem d8915 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b89 : ¬ v 89 := u7x0 (d8890 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u6x0 (d8891 v h) b89 (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b40 : ¬ v 40 := u7x0 (d8901 v h) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b47 : v 47 := u6x0 (d8913 v h) b40 (neg2 b55) b84 b36 (neg2 b85)
  have b72 : v 72 := u7x0 (d8914 v h) (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  exact u9x9 (d8912 v h) (neg2 b47) (neg2 b72) (neg2 b37) (neg2 b55) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)

theorem d8917 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 62 ∨ ¬ v 63 ∨ v 70 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b5 : v 5 := u5x2 h.g7.c922 (neg2 b85) b1 (neg2 b57) b70
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b67 : v 67 := u4x3 h.g23.c4099 b46 (neg2 b56) (neg2 b63)
  have b74 : ¬ v 74 := u5x2 h.g36.c6691 (neg2 b56) b46 (neg2 b81) b89
  have b25 : v 25 := u5x1 h.g13.c2738 (neg2 b81) b55 b62 (neg2 b67)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  exact u4x4 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b25) (neg2 b32)

theorem d8918 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 40 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b57 : ¬ v 57 := u13x0 (d8917 v h) b62 (neg2 b63) b70 (neg2 b29) b89 (neg2 b32) (neg2 b47) b55 (neg2 b4) (neg2 b81) b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b18 : v 18 := u5x1 h.g11.c2089 (neg2 b81) b55 b62 b69
  have b46 : v 46 := u5x1 h.g26.c4387 (neg2 b81) b55 (neg2 b63) b69
  have b25 : v 25 := u5x1 h.g13.c2737 (neg2 b81) b55 b62 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b29) (neg2 b18) (neg2 b32)
  have b19 : ¬ v 19 := u4x2 h.g2.c310 (neg2 b18) (neg2 b46) (neg2 b47)
  have b22 : ¬ v 22 := u4x0 h.g2.c318 (neg2 b29) (neg2 b25) (neg2 b32)
  have b26 : ¬ v 26 := u4x2 h.g3.c373 (neg2 b25) (neg2 b46) (neg2 b47)
  have b20 : v 20 := u5x3 h.g11.c2221 (neg2 b85) b15 b19 b70
  have b21 : v 21 := u4x3 h.g10.c1758 b15 b19 b57
  have b27 : v 27 := u5x3 h.g14.c2869 (neg2 b85) b22 b26 b70
  have b28 : v 28 := u4x3 h.g12.c2406 b22 b26 b57
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d8919 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 70 ∨ v 40 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 75 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b46 : v 46 := u5x1 h.g26.c4388 (neg2 b81) b55 (neg2 b63) (neg2 b70)
  have b43 : ¬ v 43 := u4x1 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b12 : ¬ v 12 := u4x2 h.g2.c226 (neg2 b11) (neg2 b46) (neg2 b47)
  have b30 : ¬ v 30 := u4x0 h.g3.c407 (neg2 b44) (neg2 b32) (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g1.c113 (neg2 b44) (neg2 b4) (neg2 b46)
  have b78 : ¬ v 78 := u5x0 h.g25.c4307 b43 b55 (neg2 b63) (neg2 b70)
  have b86 : v 86 := u4x3 h.g38.c7126 b12 (neg2 b75) b40
  exact u4x4 h.g31.c5159 b2 b30 b78 (neg2 b86)

theorem d8920 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 63 ∨ ¬ v 11 ∨ ¬ v 44 ∨ v 40 ∨ v 1 ∨ ¬ v 47 ∨ ¬ v 75 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u4x2 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b47)
  have b12 : ¬ v 12 := u4x2 h.g2.c226 (neg2 b11) (neg2 b46) (neg2 b47)
  have b2 : ¬ v 2 := u4x0 h.g1.c113 (neg2 b44) (neg2 b4) (neg2 b46)
  have b9 : ¬ v 9 := u4x0 h.g1.c218 (neg2 b44) (neg2 b11) (neg2 b46)
  have b64 : ¬ v 64 := u5x4 h.g7.c920 (neg2 b85) b1 b5 b63
  have b86 : v 86 := u4x3 h.g38.c7126 b12 (neg2 b75) b40
  have b65 : ¬ v 65 := u5x4 h.g9.c1595 (neg2 b86) b9 b12 b63
  have b57 : ¬ v 57 := u4x2 h.g4.c463 b2 b5 b65
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d8921 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 70 ∨ v 40 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 75 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u12x0 (d8919 v h) (neg2 b11) (neg2 b44) (neg2 b70) b40 (neg2 b29) (neg2 b32) (neg2 b47) (neg2 b75) b55 (neg2 b4) (neg2 b81)
  have b69 : ¬ v 69 := u5x4 h.g21.c3836 (neg2 b85) b36 b40 b63
  have b42 : v 42 := u5x4 h.g21.c3837 (neg2 b85) b36 b40 b63
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b46 : ¬ v 46 := u11x0 (d8920 v h) b63 (neg2 b11) (neg2 b44) b40 b1 (neg2 b47) (neg2 b75) (neg2 b4) b36 (neg2 b85)
  have b62 : v 62 := u5x3 h.g25.c4384 (neg2 b81) b46 b55 b69
  have b48 : v 48 := u5x3 h.g26.c4390 (neg2 b81) b46 b55 b69
  have b77 : v 77 := u5x2 h.g38.c7058 (neg2 b70) b46 b84 (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7342 (neg2 b62) b40 (neg2 b75)
  have b5 : v 5 := u12x0 (d8911 v h) b49 (neg2 b70) (neg2 b77) (neg2 b64) (neg2 b68) b40 b1 (neg2 b32) (neg2 b75) (neg2 b4) (neg2 b85)
  have b6 : v 6 := u5x1 h.g44.c7877 (neg2 b64) (neg2 b76) b84 (neg2 b90)
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d8922 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 25 ∨ ¬ v 22 ∨ v 11 ∨ v 40 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 55 ∨ v 84 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u5x3 h.g9.c1441 (neg2 b81) b11 b55 b69
  have b27 : v 27 := u5x3 h.g13.c2743 (neg2 b81) b25 b55 b69
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7342 (neg2 b62) b40 (neg2 b75)
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27)
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d8923 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u11x0 (d8918 v h) b40 (neg2 b29) b89 (neg2 b32) (neg2 b47) b55 (neg2 b4) (neg2 b81) b36 (neg2 b85)
  have b44 : v 44 := u4x1 h.g32.c5772 (neg2 b70) (neg2 b72) b84
  have b11 : ¬ v 11 := u14x0 (d8921 v h) (neg2 b44) (neg2 b70) b40 (neg2 b29) (neg2 b32) (neg2 b47) (neg2 b75) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b69 : v 69 := u10x0 (d8922 v h) b25 (neg2 b22) b11 b40 (neg2 b29) (neg2 b75) b55 b84 (neg2 b81)
  have b41 : v 41 := u4x2 h.g21.c3761 (neg2 b75) b40 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3539 b36 b40 (neg2 b69)
  have b76 : ¬ v 76 := u6x1 (d8905 v h) (neg2 b70) (neg2 b41) (neg2 b72) (neg2 b37) b84
  exact u5x5 h.g29.c4769 (neg2 b57) b1 b76 b36 (neg2 b85)

theorem d8925 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 67 ∨ v 65 ∨ v 25 ∨ v 11 ∨ v 70 ∨ v 44 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x1 h.g23.c4042 b44 b58 b65
  have b51 : v 51 := u4x1 h.g23.c4033 b44 b58 b65
  have b60 : ¬ v 60 := u5x3 h.g14.c2929 (neg2 b88) b25 b56 b70
  exact u4x4 h.g8.c1153 b11 (neg2 b51) b60 b67

theorem d8926 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 77 ∨ v 25 ∨ v 11 ∨ v 70 ∨ v 44 ∨ ¬ v 47 ∨ v 55 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b65 : ¬ v 65 := u5x4 h.g9.c1442 (neg2 b81) b11 b55 b62
  have b14 : v 14 := u5x4 h.g9.c1443 (neg2 b81) b11 b55 b62
  have b67 : ¬ v 67 := u5x4 h.g13.c2738 (neg2 b81) b25 b55 b62
  have b58 : v 58 := u8x0 (d8925 v h) b67 b65 b25 b11 b70 b44 (neg2 b88)
  have b53 : v 53 := u4x1 h.g8.c1147 b11 (neg2 b58) b67
  have b12 : v 12 := u5x2 h.g10.c1651 (neg2 b88) b11 (neg2 b58) b70
  have b56 : v 56 := u5x2 h.g9.c1633 (neg2 b88) b11 (neg2 b58) b70
  have b63 : v 63 := u5x3 h.g14.c2935 (neg2 b88) b25 (neg2 b53) b70
  have b49 : ¬ v 49 := u4x3 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b14)
  exact u4x4 h.g25.c4290 (neg2 b77) b49 (neg2 b56) (neg2 b63)

theorem d8927 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 25 ∨ v 11 ∨ v 44 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 72 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b62 : v 62 := u10x0 (d8926 v h) (neg2 b77) b25 b11 b70 b44 (neg2 b47) b55 (neg2 b81) (neg2 b88)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b6 : v 6 := u5x3 h.g7.c916 (neg2 b85) b1 (neg2 b50) b70
  have b63 : v 63 := u5x3 h.g7.c910 (neg2 b85) b1 (neg2 b50) b70
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b83 : v 83 := u4x3 h.g32.c5583 (neg2 b63) b44 (neg2 b72)
  have b68 : v 68 := u5x4 h.g24.c4153 (neg2 b72) b44 (neg2 b56) (neg2 b63)
  exact u4x4 h.g17.c3284 (neg2 b83) b34 b55 (neg2 b68)

theorem d8928 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 40 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b69 : ¬ v 69 := u13x0 (d8927 v h) b25 b11 b44 b1 (neg2 b32) (neg2 b47) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u5x3 h.g9.c1441 (neg2 b81) b11 b55 b69
  have b58 : ¬ v 58 := u5x3 h.g9.c1444 (neg2 b81) b11 b55 b69
  have b60 : ¬ v 60 := u5x3 h.g13.c2740 (neg2 b81) b25 b55 b69
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b65 : v 65 := u4x3 h.g23.c4042 b44 (neg2 b56) b58
  have b9 : v 9 := u5x1 h.g32.c5637 (neg2 b65) (neg2 b72) b84 b44
  have b12 : v 12 := u4x1 h.g9.c1163 b11 b60 (neg2 b65)
  exact u4x4 h.g1.c198 (neg2 b9) (neg2 b37) (neg2 b12) (neg2 b40)

theorem d8929 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 82 ∨ ¬ v 22 ∨ v 70 ∨ v 44 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b27 : v 27 := u5x3 h.g13.c2743 (neg2 b81) b25 b55 b69
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b27)
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b33 : v 33 := u4x1 h.g17.c3274 (neg2 b82) b34 b69
  have b63 : ¬ v 63 := u4x0 h.g32.c5583 b44 (neg2 b72) b83
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  exact u5x5 h.g7.c919 (neg2 b85) b1 b5 b63 b70

theorem d8930 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 22 ∨ ¬ v 11 ∨ v 70 ∨ v 44 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b82 : v 82 := u5x3 h.g32.c5392 (neg2 b56) b44 (neg2 b72) b89
  have b69 : v 69 := u12x0 (d8929 v h) (neg2 b82) (neg2 b22) b70 b44 (neg2 b29) (neg2 b32) (neg2 b72) b55 (neg2 b4) (neg2 b81) (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b6 : v 6 := u5x3 h.g7.c916 (neg2 b85) b1 (neg2 b50) b70
  have b63 : v 63 := u5x3 h.g7.c910 (neg2 b85) b1 (neg2 b50) b70
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b83 : v 83 := u4x3 h.g32.c5583 (neg2 b63) b44 (neg2 b72)
  have b65 : v 65 := u4x3 h.g23.c4045 b44 (neg2 b56) (neg2 b63)
  exact u4x4 h.g9.c1502 (neg2 b83) b13 b55 (neg2 b65)

theorem d8931 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 35 ∨ v 62 ∨ v 70 ∨ v 44 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b82 : v 82 := u5x3 h.g32.c5392 (neg2 b56) b44 (neg2 b72) b89
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c821 (neg2 b82) b5 b55 b62
  exact u4x4 h.g23.c4015 b43 (neg2 b56) b57 b64

theorem d8932 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 8 ∨ ¬ v 11 ∨ v 70 ∨ v 1 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u5x3 h.g7.c907 (neg2 b85) b1 b56 b70
  have b13 : v 13 := u5x3 h.g9.c1555 (neg2 b85) b8 b56 b70
  exact u4x4 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6) (neg2 b13)

theorem d8933 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 11 ∨ v 70 ∨ v 44 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b56 : v 56 := u7x0 (d8932 v h) b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)
  have b82 : v 82 := u5x3 h.g32.c5392 (neg2 b56) b44 (neg2 b72) b89
  have b35 : v 35 := u13x1 (d8931 v h) (neg2 b56) b62 b70 b44 (neg2 b29) b89 (neg2 b32) (neg2 b47) (neg2 b72) b55 (neg2 b4) (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b14 : ¬ v 14 := u4x2 h.g1.c186 (neg2 b11) (neg2 b32) (neg2 b35)
  have b5 : v 5 := u5x1 h.g6.c822 (neg2 b82) b55 b62 b7
  have b12 : v 12 := u4x1 h.g9.c1488 (neg2 b82) b62 b14
  exact u4x4 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5) (neg2 b12)

theorem d8934 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b40 : v 40 := u13x0 (d8923 v h) (neg2 b29) b89 (neg2 b32) (neg2 b47) (neg2 b75) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b11 : v 11 := u12x0 (d8928 v h) (neg2 b40) (neg2 b29) (neg2 b32) (neg2 b47) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b56 : v 56 := u7x0 (d8932 v h) b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)
  have b62 : v 62 := u12x0 (d8933 v h) (neg2 b11) b70 b44 (neg2 b29) b89 (neg2 b32) (neg2 b47) (neg2 b72) b55 (neg2 b4) (neg2 b85)
  have b22 : ¬ v 22 := u14x1 (d8930 v h) (neg2 b62) (neg2 b11) b70 b44 (neg2 b29) b89 (neg2 b32) (neg2 b72) b55 (neg2 b4) (neg2 b81) b36 (neg2 b85)
  have b74 : v 74 := u4x1 h.g27.c4553 b22 b36 (neg2 b85)
  have b39 : v 39 := u5x1 h.g37.c6854 (neg2 b62) (neg2 b74) (neg2 b81) (neg2 b88)
  have b46 : v 46 := u5x1 h.g36.c6691 (neg2 b56) (neg2 b74) (neg2 b81) b89
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d8935 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 h.g27.c4544 b29 b36 (neg2 b85)
  exact u6x6 (d8822 v h) b36 (neg2 b15) b29 (neg2 b81) b84 (neg2 b85)

theorem d8936 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b89 : v 89 := u12x1 (d8934 v h) (neg2 b29) (neg2 b32) (neg2 b47) (neg2 b75) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u7x0 (d8885 v h) (neg2 b32) (neg2 b89) (neg2 b75) b71 (neg2 b4) b84
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b11 : v 11 := u12x0 (d8928 v h) (neg2 b40) (neg2 b29) (neg2 b32) (neg2 b47) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g32.c5772 b44 (neg2 b72) b84
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b56 : v 56 := u7x0 (d8932 v h) b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)
  have b82 : v 82 := u4x3 h.g32.c5394 (neg2 b56) b44 (neg2 b72)
  have b12 : v 12 := u4x0 h.g38.c7124 (neg2 b75) (neg2 b82) (neg2 b89)
  have b5 : v 5 := u4x0 h.g38.c7097 (neg2 b75) (neg2 b82) (neg2 b89)
  exact u4x4 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5) (neg2 b12)

theorem d8937 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 72 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : v 11 := u4x0 h.g35.c6485 b32 (neg2 b81) (neg2 b88)
  have b18 : v 18 := u4x0 h.g35.c6512 b32 (neg2 b81) (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  exact u6x6 (d8810 v h) b54 b61 (neg2 b11) (neg2 b18) (neg2 b72) b68

theorem d8938 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 8 ∨ ¬ v 11 ∨ v 70 ∨ v 1 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u5x2 h.g7.c919 (neg2 b85) b1 b63 b70
  have b12 : v 12 := u5x2 h.g9.c1567 (neg2 b85) b8 b63 b70
  exact u4x4 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5) (neg2 b12)

theorem d8939 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 47 ∨ ¬ v 75 ∨ ¬ v 32 ∨ ¬ v 29 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b63 : v 63 := u7x0 (d8938 v h) b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b34 : v 34 := u4x1 h.g17.c3284 (neg2 b83) b55 (neg2 b68)
  have b12 : ¬ v 12 := u4x2 h.g1.c184 (neg2 b11) (neg2 b32) (neg2 b33)
  have b13 : ¬ v 13 := u4x2 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b34)
  exact u5x5 h.g9.c1573 (neg2 b85) b8 b12 b13 b70

theorem d8940 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 47 ∨ ¬ v 75 ∨ v 1 ∨ ¬ v 32 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  exact u4x4 h.g17.c3284 (neg2 b83) b34 b55 (neg2 b68)

theorem d8941 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b47 : ¬ v 47 := u10x1 (d8936 v h) (neg2 b32) (neg2 b75) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b70 : ¬ v 70 := u4x0 h.g42.c7554 b47 (neg2 b75) b84
  have b11 : ¬ v 11 := u9x0 (d8939 v h) b47 (neg2 b75) (neg2 b32) (neg2 b29) b55 (neg2 b4) b84 (neg2 b85)
  have b68 : ¬ v 68 := u9x0 (d8940 v h) b47 (neg2 b75) b1 (neg2 b32) b55 (neg2 b4) b84 (neg2 b85)
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b63 : ¬ v 63 := u4x2 h.g24.c4243 (neg2 b75) b47 b68
  have b48 : v 48 := u4x2 h.g24.c4246 (neg2 b75) b47 b68
  have b40 : v 40 := u5x2 h.g21.c3835 (neg2 b85) b36 b63 b70
  have b56 : v 56 := u5x2 h.g9.c1630 (neg2 b88) b11 b63 b70
  have b5 : v 5 := u5x2 h.g7.c919 (neg2 b85) b1 b63 b70
  have b51 : ¬ v 51 := u5x2 h.g10.c1639 (neg2 b88) b11 b63 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b82 : ¬ v 82 := u5x3 h.g40.c7314 (neg2 b61) b33 (neg2 b75) b47
  have b44 : v 44 := u5x1 h.g32.c5392 (neg2 b56) (neg2 b72) b82 b89
  have b41 : ¬ v 41 := u4x2 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b58 : ¬ v 58 := u5x3 h.g9.c1444 (neg2 b81) b11 b55 b69
  exact u4x4 h.g4.c443 b2 b51 b58 (neg2 b64)

theorem d8942 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 75 ∨ ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u5x1 h.g28.c4742 (neg2 b56) b75 b36 (neg2 b85)
  have b46 : v 46 := u5x1 h.g36.c6683 (neg2 b56) b75 (neg2 b81) (neg2 b88)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32) (neg2 b46)

theorem d8943 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 56 ∨ v 50 ∨ ¬ v 32 ∨ ¬ v 29 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b62 : ¬ v 62 := u5x3 h.g21.c3820 (neg2 b85) b36 b56 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c904 (neg2 b85) b1 b56 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3521 b36 b50 b57
  have b11 : v 11 := u5x1 h.g9.c1441 (neg2 b81) b55 b62 b69
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  exact u7x7 (d8932 v h) b56 b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)

theorem d8945 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 70 ∨ v 50 ∨ v 1 ∨ ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  exact u6x6 (d8905 v h) (neg2 b70) (neg2 b76) (neg2 b41) (neg2 b72) (neg2 b37) b84

theorem d8946 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 69 ∨ ¬ v 44 ∨ ¬ v 70 ∨ v 56 ∨ v 50 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 37 ∨ v 71 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b62 : v 62 := u5x3 h.g6.c712 (neg2 b78) b1 b55 b69
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b63 : v 63 := u5x3 h.g7.c902 (neg2 b85) b1 b56 (neg2 b64)
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  exact u5x5 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b63) (neg2 b70)

theorem d8947 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 40 ∨ v 69 ∨ ¬ v 44 ∨ ¬ v 70 ∨ v 56 ∨ v 50 ∨ v 1 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 29 ∨ v 55 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u5x3 h.g6.c712 (neg2 b78) b1 b55 b69
  have b57 : ¬ v 57 := u5x3 h.g6.c715 (neg2 b78) b1 b55 b69
  have b42 : v 42 := u4x3 h.g19.c3543 b36 b40 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b63 : v 63 := u5x3 h.g7.c902 (neg2 b85) b1 b56 (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u5x5 h.g26.c4389 (neg2 b81) b46 b55 (neg2 b63) b49

theorem d8948 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 40 ∨ ¬ v 44 ∨ ¬ v 70 ∨ v 56 ∨ v 1 ∨ ¬ v 37 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b42 : v 42 := u4x3 h.g19.c3543 b36 b40 (neg2 b62)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b49 : ¬ v 49 := u4x3 h.g4.c431 (neg2 b37) (neg2 b44) (neg2 b42)
  have b48 : v 48 := u4x1 h.g45.c8040 (neg2 b70) (neg2 b76) b84
  have b63 : v 63 := u5x3 h.g7.c902 (neg2 b85) b1 b56 (neg2 b64)
  have b6 : v 6 := u5x3 h.g7.c908 (neg2 b85) b1 b56 (neg2 b64)
  have b46 : v 46 := u5x1 h.g26.c4389 (neg2 b81) b55 (neg2 b63) b49
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d8949 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 37 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : ¬ v 75 := u8x0 (d8941 v h) (neg2 b72) (neg2 b37) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  have b56 : ¬ v 56 := u8x0 (d8942 v h) b75 (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b70 : v 70 := u10x0 (d8943 v h) b56 b50 (neg2 b32) (neg2 b29) b55 (neg2 b4) (neg2 b81) b36 (neg2 b85)
  have b44 : v 44 := u4x1 h.g32.c5772 (neg2 b70) (neg2 b72) b84
  have b69 : ¬ v 69 := u9x0 (d8945 v h) (neg2 b70) b50 b1 (neg2 b72) (neg2 b37) b84 b36 (neg2 b85)
  have b47 : v 47 := u15x0 (d8946 v h) b69 (neg2 b44) (neg2 b70) b56 b50 b1 (neg2 b32) (neg2 b37) b71 b55 (neg2 b4) b84 b36 (neg2 b85)
  have b40 : ¬ v 40 := u4x2 h.g4.c429 (neg2 b37) (neg2 b44) (neg2 b47)
  have b78 : ¬ v 78 := u15x0 (d8947 v h) b40 b69 (neg2 b44) (neg2 b70) b56 b50 b1 (neg2 b32) (neg2 b37) (neg2 b29) b55 (neg2 b81) b36 (neg2 b85)
  have b62 : ¬ v 62 := u13x0 (d8948 v h) b40 (neg2 b44) (neg2 b70) b56 b1 (neg2 b37) b55 (neg2 b4) b84 (neg2 b81) b36 (neg2 b85)
  have b46 : v 46 := u5x1 h.g25.c4385 (neg2 b81) b55 b62 (neg2 b70)
  have b11 : v 11 := u5x1 h.g9.c1441 (neg2 b81) b55 b62 b69
  have b33 : ¬ v 33 := u4x2 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b12 : ¬ v 12 := u4x2 h.g2.c226 (neg2 b11) (neg2 b46) (neg2 b47)
  have b30 : ¬ v 30 := u4x0 h.g3.c407 (neg2 b44) (neg2 b32) (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g1.c113 (neg2 b44) (neg2 b4) (neg2 b46)
  have b86 : v 86 := u4x3 h.g38.c7135 b12 b33 b40
  exact u4x4 h.g31.c5159 b2 b30 b78 (neg2 b86)

theorem d8950 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b11 : v 11 := u4x0 h.g35.c6467 b72 (neg2 b81) (neg2 b88)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b32 : ¬ v 32 := u7x1 (d8914 v h) b72 (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b18 : v 18 := u4x0 h.g35.c6512 b32 (neg2 b81) (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b15 : ¬ v 15 := u4x1 h.g1.c129 (neg2 b8) (neg2 b11) (neg2 b18)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b10 : v 10 := u6x2 (d8831 v h) b32 (neg2 b73) b68 (neg2 b81) (neg2 b88)
  have b3 : v 3 := u5x1 h.g5.c577 (neg2 b73) b54 b61 b68
  exact u4x4 h.g0.c12 (neg2 b3) (neg2 b10) (neg2 b4) (neg2 b11)

theorem d8951 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 18 ∨ v 61 ∨ v 68 ∨ ¬ v 11 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u4x0 h.g0.c12 (neg2 b10) (neg2 b4) (neg2 b11)
  have b17 : ¬ v 17 := u4x1 h.g1.c138 (neg2 b10) (neg2 b11) (neg2 b18)
  have b5 : v 5 := u5x2 h.g5.c595 (neg2 b73) b3 b61 b68
  have b19 : v 19 := u5x2 h.g10.c1891 (neg2 b73) b17 b61 b68
  exact u4x4 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b5) (neg2 b19)

theorem d8952 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 18 ∨ ¬ v 4 ∨ v 61 ∨ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u7x0 (d8951 v h) (neg2 b73) (neg2 b18) b61 b68 (neg2 b11) (neg2 b4)
  have b12 : v 12 := u5x2 h.g9.c1243 (neg2 b73) b10 b61 b68
  have b5 : ¬ v 5 := u4x2 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b12)
  have b19 : ¬ v 19 := u4x3 h.g1.c142 (neg2 b11) (neg2 b18) (neg2 b12)
  have b3 : v 3 := u5x1 h.g5.c595 (neg2 b73) b5 b61 b68
  have b17 : v 17 := u5x1 h.g10.c1891 (neg2 b73) b19 b61 b68
  exact u4x4 h.g0.c33 (neg2 b3) (neg2 b17) (neg2 b4) (neg2 b18)

theorem d8953 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 61 ∨ v 68 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b29) (neg2 b18) (neg2 b32)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  exact u6x6 (d8952 v h) (neg2 b73) (neg2 b18) (neg2 b4) b61 b68 (neg2 b11)

theorem d8954 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 73 ∨ v 61 ∨ v 68 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b54 : v 54 := u5x2 h.g20.c3655 (neg2 b72) b37 b61 b68
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b3 : v 3 := u5x1 h.g5.c595 (neg2 b73) b5 b61 b68
  have b2 : v 2 := u5x1 h.g5.c568 (neg2 b72) b5 b61 b68
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  have b56 : ¬ v 56 := u8x0 (d8942 v h) b75 (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b30 : ¬ v 30 := u4x1 h.g0.c71 (neg2 b2) (neg2 b4) (neg2 b32)
  have b70 : v 70 := u10x0 (d8943 v h) b56 b50 (neg2 b32) (neg2 b29) b55 (neg2 b4) (neg2 b81) b36 (neg2 b85)
  have b44 : v 44 := u4x3 h.g32.c5355 (neg2 b54) b30 b37
  have b45 : v 45 := u4x1 h.g34.c6420 (neg2 b70) (neg2 b73) b84
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b44) (neg2 b3) (neg2 b45)

theorem d8955 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 68 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b86 : ¬ v 86 := u5x4 (d8840 v h) b37 (neg2 b72) (neg2 b81) b84
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b54 : v 54 := u5x2 h.g20.c3655 (neg2 b72) b37 b61 b68
  have b18 : ¬ v 18 := u9x0 (d8953 v h) b61 b68 (neg2 b11) (neg2 b32) (neg2 b29) (neg2 b4) b36 (neg2 b85)
  have b73 : v 73 := u4x1 h.g35.c6494 b18 (neg2 b81) (neg2 b88)
  have b5 : v 5 := u9x0 (d8954 v h) (neg2 b73) b61 b68 b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5)
  have b82 : ¬ v 82 := u4x2 h.g38.c7132 b12 b33 b86
  have b10 : v 10 := u5x1 h.g9.c1243 (neg2 b73) b12 b61 b68
  have b9 : v 9 := u5x1 h.g9.c1216 (neg2 b72) b12 b61 b68
  have b31 : ¬ v 31 := u4x1 h.g1.c180 (neg2 b10) (neg2 b11) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b9) (neg2 b4) (neg2 b11)
  have b45 : v 45 := u5x4 h.g33.c5988 (neg2 b54) b31 (neg2 b73) b82
  have b44 : v 44 := u4x3 h.g31.c5148 b2 b71 b37
  exact u4x4 h.g1.c217 (neg2 b9) (neg2 b44) (neg2 b10) (neg2 b45)

theorem d8956 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 44 ∨ ¬ v 54 ∨ v 82 ∨ v 12 ∨ v 33 ∨ ¬ v 73 ∨ ¬ v 61 ∨ v 68 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b31 : ¬ v 31 := u4x1 h.g1.c180 (neg2 b10) (neg2 b11) (neg2 b32)
  have b9 : ¬ v 9 := u4x0 h.g1.c217 (neg2 b44) (neg2 b10) (neg2 b45)
  have b35 : v 35 := u4x3 h.g15.c3111 b31 b33 (neg2 b61)
  have b89 : v 89 := u5x4 h.g33.c5986 (neg2 b54) b31 (neg2 b73) b82
  have b13 : v 13 := u5x3 h.g9.c1222 (neg2 b72) b9 b12 b68
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b83 : v 83 := u4x2 h.g40.c7319 (neg2 b61) b33 (neg2 b89)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b13)
  exact u4x4 h.g7.c855 (neg2 b83) b6 b55 b7

theorem d8957 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 44 ∨ ¬ v 54 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 61 ∨ v 68 ∨ ¬ v 11 ∨ v 86 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5)
  have b40 : v 40 := u4x2 h.g38.c7135 b12 b33 b86
  have b82 : ¬ v 82 := u4x2 h.g38.c7132 b12 b33 b86
  have b10 : ¬ v 10 := u15x0 (d8956 v h) (neg2 b45) (neg2 b44) (neg2 b54) b82 b12 b33 (neg2 b73) (neg2 b61) b68 (neg2 b11) (neg2 b32) (neg2 b72) b55 (neg2 b4)
  have b38 : v 38 := u4x2 h.g33.c5830 b10 (neg2 b73) b86
  have b13 : v 13 := u5x3 h.g9.c1249 (neg2 b73) b10 b12 b68
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  have b34 : ¬ v 34 := u4x3 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b13)
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b89 : ¬ v 89 := u5x0 h.g18.c3454 b33 (neg2 b54) b34 b70
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d8958 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 82 ∨ ¬ v 73 ∨ v 8 ∨ ¬ v 11 ∨ v 1 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x0 h.g33.c6042 b45 (neg2 b73) b82
  have b70 : ¬ v 70 := u4x0 h.g34.c6420 b45 (neg2 b73) b84
  exact u7x7 (d8932 v h) b56 b8 (neg2 b11) b70 b1 (neg2 b4) (neg2 b85)

theorem d8959 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 79 ∨ v 37 ∨ ¬ v 72 ∨ v 55 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u5x0 h.g32.c5559 b37 (neg2 b72) (neg2 b79) b44
  have b69 : ¬ v 69 := u5x0 h.g32.c5745 b37 (neg2 b72) b84 b44
  exact u5x5 h.g25.c4330 (neg2 b79) b44 b55 b62 b69

theorem d8960 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 61 ∨ v 68 ∨ v 8 ∨ ¬ v 11 ∨ v 86 ∨ v 1 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5)
  have b82 : ¬ v 82 := u4x2 h.g38.c7132 b12 b33 b86
  have b40 : v 40 := u4x2 h.g38.c7135 b12 b33 b86
  have b79 : v 79 := u4x2 h.g38.c7129 b12 b33 b86
  have b45 : v 45 := u9x0 (d8958 v h) b82 (neg2 b73) b8 (neg2 b11) b1 (neg2 b4) b84 (neg2 b85)
  have b44 : v 44 := u6x0 (d8959 v h) (neg2 b79) b37 (neg2 b72) b55 b84
  have b54 : ¬ v 54 := u14x2 (d8957 v h) (neg2 b45) (neg2 b44) (neg2 b5) (neg2 b73) (neg2 b61) b68 (neg2 b11) b86 (neg2 b32) (neg2 b72) b55 (neg2 b4) b84
  have b41 : v 41 := u5x3 h.g20.c3661 (neg2 b72) b37 b54 b68
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b2 : v 2 := u5x1 h.g5.c556 (neg2 b72) b54 b6 b68
  have b3 : v 3 := u5x1 h.g5.c583 (neg2 b73) b54 b6 b68
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b44) (neg2 b3) (neg2 b45)

theorem d8961 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 22 ∨ v 68 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b61 : v 61 := u8x0 (d8955 v h) b68 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b41 : v 41 := u5x3 h.g20.c3661 (neg2 b72) b37 b54 b68
  have b62 : ¬ v 62 := u5x3 h.g20.c3658 (neg2 b72) b37 b54 b68
  have b69 : v 69 := u5x4 h.g13.c2737 (neg2 b81) b25 b55 b62
  have b28 : v 28 := u5x4 h.g13.c2739 (neg2 b81) b25 b55 b62
  have b91 : v 91 := u5x4 h.g32.c5743 (neg2 b69) b37 (neg2 b72) b84
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b42 : v 42 := u5x0 (d8741 v h) (neg2 b4) (neg2 b11) b35 (neg2 b91)
  have b56 : v 56 := u4x2 h.g19.c3498 (neg2 b91) b35 (neg2 b61)
  have b33 : v 33 := u4x2 h.g19.c3516 (neg2 b91) b35 (neg2 b61)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b75 : v 75 := u8x1 (d8942 v h) (neg2 b56) (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  exact u4x4 h.g13.c2599 (neg2 b75) b26 b27 b68

theorem d8962 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 54 ∨ v 25 ∨ ¬ v 22 ∨ ¬ v 61 ∨ v 37 ∨ ¬ v 72 ∨ ¬ v 29 ∨ v 55 ∨ v 84 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u5x4 h.g13.c2737 (neg2 b81) b25 b55 b62
  have b28 : v 28 := u5x4 h.g13.c2739 (neg2 b81) b25 b55 b62
  have b91 : v 91 := u5x4 h.g32.c5743 (neg2 b69) b37 (neg2 b72) b84
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  exact u4x4 h.g19.c3507 (neg2 b91) b35 (neg2 b54) (neg2 b61)

theorem d8963 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 68 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u8x0 (d8955 v h) b68 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b86 : ¬ v 86 := u5x4 (d8840 v h) b37 (neg2 b72) (neg2 b81) b84
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b73 : v 73 := u4x1 h.g35.c6494 b18 (neg2 b81) (neg2 b88)
  have b74 : ¬ v 74 := u4x1 h.g35.c6503 b18 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b5 : ¬ v 5 := u15x0 (d8960 v h) (neg2 b73) (neg2 b61) b68 b8 (neg2 b11) b86 b1 b37 (neg2 b32) (neg2 b72) b55 (neg2 b4) b84 (neg2 b85)
  have b54 : v 54 := u9x0 (d8961 v h) (neg2 b22) b68 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : v 62 := u11x0 (d8962 v h) (neg2 b54) b25 (neg2 b22) (neg2 b61) b37 (neg2 b72) (neg2 b29) b55 b84 (neg2 b81)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b90 : v 90 := u4x3 h.g32.c5560 (neg2 b62) b37 (neg2 b72)
  have b6 : v 6 := u4x1 h.g5.c682 (neg2 b76) b5 b68
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b51 : ¬ v 51 := u4x2 h.g9.c1321 (neg2 b76) b13 b68
  have b65 : ¬ v 65 := u5x0 h.g44.c7904 b13 (neg2 b76) b84 (neg2 b90)
  exact u4x4 h.g19.c3550 b37 b51 (neg2 b62) b65

theorem d8964 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 5 ∨ ¬ v 18 ∨ v 68 ∨ ¬ v 11 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x1 h.g5.c682 (neg2 b76) b5 b68
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b4) (neg2 b18) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b19 : v 19 := u4x2 h.g11.c1978 (neg2 b76) b20 b68
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  exact u4x4 h.g1.c142 (neg2 b11) (neg2 b18) (neg2 b12) (neg2 b19)

theorem d8965 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 83 ∨ v 20 ∨ ¬ v 54 ∨ ¬ v 18 ∨ ¬ v 61 ∨ v 68 ∨ ¬ v 11 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u4x3 h.g1.c184 (neg2 b11) (neg2 b32) (neg2 b12)
  have b19 : ¬ v 19 := u4x3 h.g1.c142 (neg2 b11) (neg2 b18) (neg2 b12)
  have b89 : ¬ v 89 := u4x3 h.g40.c7319 (neg2 b61) b33 b83
  have b16 : v 16 := u5x1 h.g10.c1870 (neg2 b72) b19 b20 b68
  have b30 : v 30 := u5x1 h.g32.c5344 (neg2 b54) (neg2 b72) b37 b89
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b30) (neg2 b18) (neg2 b32)

theorem d8966 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 54 ∨ v 58 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 61 ∨ v 68 ∨ v 8 ∨ ¬ v 11 ∨ v 86 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b4) (neg2 b18) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b83 : ¬ v 83 := u4x2 h.g42.c7618 b13 b34 b86
  have b12 : ¬ v 12 := u11x0 (d8965 v h) b83 b20 (neg2 b54) (neg2 b18) (neg2 b61) b68 (neg2 b11) b37 (neg2 b32) (neg2 b72)
  have b65 : ¬ v 65 := u5x4 h.g9.c1574 (neg2 b85) b8 b12 b13
  have b9 : v 9 := u5x1 h.g9.c1222 (neg2 b72) b12 b13 b68
  have b2 : v 2 := u4x0 h.g4.c460 b5 b58 b65
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b11)

theorem d8967 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 57 ∨ v 5 ∨ v 68 ∨ v 1 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d8968 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b86 : ¬ v 86 := u5x4 (d8840 v h) b37 (neg2 b72) (neg2 b81) b84
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b61 : v 61 := u8x0 (d8955 v h) b68 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b18 : v 18 := u8x0 (d8963 v h) b68 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b29) (neg2 b18) (neg2 b32)
  have b73 : v 73 := u4x1 h.g27.c4526 b15 b36 (neg2 b85)
  have b5 : ¬ v 5 := u15x0 (d8960 v h) (neg2 b73) (neg2 b61) b68 b8 (neg2 b11) b86 b1 b37 (neg2 b32) (neg2 b72) b55 (neg2 b4) b84 (neg2 b85)
  have b76 : ¬ v 76 := u6x0 (d8964 v h) b5 (neg2 b18) b68 (neg2 b11) (neg2 b4)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b58 : ¬ v 58 := u5x0 h.g29.c4796 b8 b76 b36 (neg2 b85)
  have b6 : v 6 := u7x0 (d8967 v h) b57 b5 b68 b1 b36 (neg2 b85)
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b4) (neg2 b18) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b54 : ¬ v 54 := u15x1 (d8966 v h) (neg2 b6) b58 b5 (neg2 b18) (neg2 b61) b68 b8 (neg2 b11) b86 b37 (neg2 b32) (neg2 b72) (neg2 b4) (neg2 b85)
  have b16 : v 16 := u5x1 h.g10.c1852 (neg2 b72) b54 b20 b68
  have b9 : v 9 := u5x1 h.g9.c1204 (neg2 b72) b54 b13 b68
  exact u4x4 h.g1.c134 (neg2 b9) (neg2 b16) (neg2 b11) (neg2 b18)

theorem d8969 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : ¬ v 86 := u5x4 (d8840 v h) b37 (neg2 b72) (neg2 b81) b84
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b48 : v 48 := u4x3 h.g45.c7995 (neg2 b68) b34 b84
  have b83 : ¬ v 83 := u4x2 h.g42.c7618 b13 b34 b86
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b79 : v 79 := u4x2 h.g42.c7615 b13 b34 b86
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u4x1 h.g48.c8480 (neg2 b61) b83 (neg2 b91)
  have b30 : v 30 := u5x1 h.g32.c5527 (neg2 b61) (neg2 b72) b83 b90
  have b62 : ¬ v 62 := u4x0 h.g32.c5560 b37 (neg2 b72) b90
  have b44 : v 44 := u6x0 (d8959 v h) (neg2 b79) b37 (neg2 b72) b55 b84
  have b49 : v 49 := u5x4 h.g25.c4386 (neg2 b81) b46 b55 b62
  exact u4x4 h.g3.c410 (neg2 b30) (neg2 b44) (neg2 b35) (neg2 b49)

theorem d8971 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 83 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 72 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x1 h.g32.c5527 (neg2 b61) (neg2 b72) b83 b90
  have b33 : v 33 := u4x1 h.g40.c7318 (neg2 b61) b83 b90
  have b35 : v 35 := u4x1 h.g48.c8479 (neg2 b61) b83 b90
  have b9 : ¬ v 9 := u4x0 h.g1.c176 (neg2 b30) (neg2 b11) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b58 : ¬ v 58 := u5x0 h.g32.c5446 b9 (neg2 b72) b83 b90
  exact u4x4 h.g4.c462 b2 b5 b58 b7

theorem d8974 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 61 ∨ ¬ v 68 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 55 ∨ ¬ v 4 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b83 : ¬ v 83 := u4x0 h.g17.c3284 b34 b55 (neg2 b68)
  exact u7x7 (d8971 v h) b90 b83 (neg2 b61) (neg2 b11) (neg2 b32) (neg2 b72) (neg2 b4)

theorem d8975 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 71 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b30 : v 30 := u5x1 h.g32.c5533 (neg2 b61) (neg2 b72) b37 b90
  have b83 : v 83 := u7x1 (d8971 v h) b90 (neg2 b61) (neg2 b11) (neg2 b32) (neg2 b72) (neg2 b4)
  have b2 : ¬ v 2 := u4x0 h.g0.c71 (neg2 b30) (neg2 b4) (neg2 b32)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b44 : v 44 := u4x3 h.g31.c5148 b2 b71 b37
  exact u4x4 h.g3.c409 (neg2 b30) (neg2 b44) (neg2 b34) (neg2 b48)

theorem d8976 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 68 ∨ v 8 ∨ ¬ v 11 ∨ v 1 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ v 71 ∨ v 55 ∨ ¬ v 4 ∨ v 84 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u11x0 (d8969 v h) (neg2 b61) (neg2 b68) (neg2 b11) b37 (neg2 b32) (neg2 b72) b55 (neg2 b4) b84 (neg2 b81)
  have b34 : v 34 := u9x0 (d8974 v h) (neg2 b61) (neg2 b68) (neg2 b11) (neg2 b32) (neg2 b72) b55 (neg2 b4) b84
  have b13 : ¬ v 13 := u4x2 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b34)
  have b90 : v 90 := u10x0 (d8975 v h) (neg2 b34) b6 (neg2 b61) (neg2 b11) b37 (neg2 b32) (neg2 b72) b71 (neg2 b4)
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  have b7 : v 7 := u5x4 h.g6.c720 (neg2 b78) b1 b55 b6
  have b14 : v 14 := u5x4 h.g9.c1368 (neg2 b78) b8 b55 b13
  exact u4x4 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7) (neg2 b14)

theorem d8977 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 68 ∨ v 8 ∨ ¬ v 11 ∨ v 1 ∨ ¬ v 32 ∨ v 71 ∨ v 55 ∨ ¬ v 4 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u4x1 h.g45.c7994 (neg2 b68) b84 (neg2 b90)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b13 : ¬ v 13 := u4x2 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b34)
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  have b7 : v 7 := u5x4 h.g6.c720 (neg2 b78) b1 b55 b6
  have b14 : v 14 := u5x4 h.g9.c1368 (neg2 b78) b8 b55 b13
  exact u4x4 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7) (neg2 b14)

theorem d8978 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 13 ∨ v 6 ∨ v 8 ∨ ¬ v 11 ∨ v 1 ∨ v 55 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u5x4 h.g6.c720 (neg2 b78) b1 b55 b6
  have b14 : v 14 := u5x4 h.g9.c1368 (neg2 b78) b8 b55 b13
  exact u4x4 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7) (neg2 b14)

theorem d8979 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 6 ∨ v 62 ∨ v 8 ∨ ¬ v 11 ∨ v 1 ∨ ¬ v 32 ∨ v 71 ∨ v 55 ∨ ¬ v 4 ∨ ¬ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : ¬ v 13 := u4x2 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b34)
  have b78 : ¬ v 78 := u8x0 (d8978 v h) b13 b6 b8 (neg2 b11) b1 b55 (neg2 b4)
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b70 : ¬ v 70 := u5x4 h.g25.c4385 (neg2 b81) b46 b55 b62
  have b5 : v 5 := u5x2 h.g7.c925 (neg2 b85) b1 b6 b70
  have b12 : v 12 := u5x2 h.g9.c1573 (neg2 b85) b8 b13 b70
  exact u4x4 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5) (neg2 b12)

theorem d8980 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u7x0 (d8968 v h) (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b61 : ¬ v 61 := u13x0 (d8976 v h) (neg2 b68) b8 (neg2 b11) b1 b37 (neg2 b32) (neg2 b72) b71 b55 (neg2 b4) b84 (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7)
  have b56 : v 56 := u5x2 h.g19.c3500 (neg2 b91) b35 b34 (neg2 b68)
  have b33 : v 33 := u5x2 h.g19.c3518 (neg2 b91) b35 b34 (neg2 b68)
  have b54 : ¬ v 54 := u5x2 h.g19.c3509 (neg2 b91) b35 b34 (neg2 b68)
  have b75 : v 75 := u8x1 (d8942 v h) (neg2 b56) (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b12 : ¬ v 12 := u4x2 h.g1.c184 (neg2 b11) (neg2 b32) (neg2 b33)
  exact u5x5 h.g9.c1281 (neg2 b75) b12 b54 b61 b14

theorem d8981 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b68 : v 68 := u7x0 (d8968 v h) (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b90 : ¬ v 90 := u10x0 (d8977 v h) (neg2 b68) b8 (neg2 b11) b1 (neg2 b32) b71 b55 (neg2 b4) b84
  have b62 : ¬ v 62 := u4x0 h.g32.c5560 b37 (neg2 b72) b90
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b7 : ¬ v 7 := u8x0 (d8980 v h) b34 (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g6.c714 b1 b55 b62 b7
  exact u4x4 h.g45.c8057 b7 b71 b78 (neg2 b91)

theorem d8982 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b68 : v 68 := u7x0 (d8968 v h) (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b90 : ¬ v 90 := u10x0 (d8977 v h) (neg2 b68) b8 (neg2 b11) b1 (neg2 b32) b71 b55 (neg2 b4) b84
  have b62 : ¬ v 62 := u4x0 h.g32.c5560 b37 (neg2 b72) b90
  have b34 : v 34 := u7x0 (d8981 v h) (neg2 b11) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  exact u12x12 (d8979 v h) (neg2 b34) b6 b62 b8 (neg2 b11) b1 (neg2 b32) b71 b55 (neg2 b4) (neg2 b81) (neg2 b85)

theorem d8983 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 62 ∨ ¬ v 91 ∨ v 27 ∨ ¬ v 34 ∨ v 6 ∨ v 25 ∨ v 1 ∨ ¬ v 32 ∨ v 71 ∨ v 55 ∨ ¬ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : v 28 := u5x4 h.g13.c2745 (neg2 b81) b25 b55 b27
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b7 : v 7 := u4x0 h.g45.c8057 b71 b78 (neg2 b91)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b70 : ¬ v 70 := u5x4 h.g25.c4385 (neg2 b81) b46 b55 b62
  have b5 : v 5 := u5x2 h.g7.c925 (neg2 b85) b1 b6 b70
  have b26 : v 26 := u5x2 h.g14.c2950 (neg2 b88) b25 b27 b70
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d8984 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 7 ∨ ¬ v 28 ∨ v 27 ∨ v 6 ∨ v 25 ∨ v 1 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u5x2 h.g7.c925 (neg2 b85) b1 b6 b70
  have b26 : v 26 := u5x2 h.g14.c2950 (neg2 b88) b25 b27 b70
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d8985 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 91 ∨ v 27 ∨ ¬ v 34 ∨ v 6 ∨ v 25 ∨ v 1 ∨ ¬ v 32 ∨ v 71 ∨ ¬ v 29 ∨ v 55 ∨ ¬ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : v 28 := u5x4 h.g13.c2745 (neg2 b81) b25 b55 b27
  have b78 : v 78 := u14x0 (d8983 v h) b62 (neg2 b91) b27 (neg2 b34) b6 b25 b1 (neg2 b32) b71 b55 (neg2 b81) (neg2 b88) (neg2 b85)
  have b7 : v 7 := u5x4 h.g6.c720 (neg2 b78) b1 b55 b6
  have b70 : v 70 := u9x0 (d8984 v h) (neg2 b7) (neg2 b28) b27 b6 b25 b1 (neg2 b88) (neg2 b85)
  have b46 : v 46 := u5x1 h.g25.c4385 (neg2 b81) b55 b62 (neg2 b70)
  have b43 : v 43 := u5x1 h.g25.c4304 (neg2 b78) b55 b62 (neg2 b70)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32) (neg2 b46)

theorem d8986 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 6 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b11 : ¬ v 11 := u6x0 (d8982 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b69 : v 69 := u5x4 h.g13.c2743 (neg2 b81) b25 b55 b27
  have b28 : v 28 := u5x4 h.g13.c2745 (neg2 b81) b25 b55 b27
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b91 : v 91 := u5x4 h.g32.c5743 (neg2 b69) b37 (neg2 b72) b84
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b62 : v 62 := u14x0 (d8985 v h) (neg2 b91) b27 (neg2 b34) b6 b25 b1 (neg2 b32) b71 (neg2 b29) b55 (neg2 b81) (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b54 : v 54 := u5x2 h.g20.c3659 (neg2 b72) b37 (neg2 b62) (neg2 b69)
  have b90 : v 90 := u4x3 h.g32.c5560 (neg2 b62) b37 (neg2 b72)
  have b42 : v 42 := u4x1 h.g48.c8504 (neg2 b62) (neg2 b77) (neg2 b91)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b61 : ¬ v 61 := u4x3 h.g19.c3507 (neg2 b91) b35 (neg2 b54)
  have b41 : v 41 := u4x2 h.g42.c7577 b6 b71 (neg2 b90)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b49 : v 49 := u4x1 h.g25.c4287 (neg2 b77) (neg2 b56) b61
  have b48 : v 48 := u5x1 h.g25.c4259 (neg2 b76) (neg2 b56) b61 (neg2 b70)
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d8987 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 34 ∨ v 6 ∨ v 37 ∨ ¬ v 72 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b90 : v 90 := u4x3 h.g32.c5560 (neg2 b62) b37 (neg2 b72)
  have b64 : ¬ v 64 := u5x0 h.g44.c7877 b6 (neg2 b76) b84 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  exact u4x4 h.g5.c673 (neg2 b76) b6 (neg2 b50) b68

theorem d8988 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b11 : ¬ v 11 := u6x0 (d8982 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u7x0 (d8986 v h) b6 b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u8x0 (d8987 v h) b34 b6 b37 (neg2 b72) b84 b36 (neg2 b85)
  have b69 : v 69 := u5x4 h.g9.c1441 (neg2 b81) b11 b55 b62
  have b28 : v 28 := u5x4 h.g13.c2739 (neg2 b81) b25 b55 b62
  have b91 : v 91 := u5x4 h.g32.c5743 (neg2 b69) b37 (neg2 b72) b84
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : v 61 := u5x3 h.g20.c3656 (neg2 b72) b37 b54 (neg2 b69)
  exact u4x4 h.g48.c8480 (neg2 b61) b35 b83 (neg2 b91)

theorem d8989 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 34 ∨ v 25 ∨ ¬ v 22 ∨ v 11 ∨ v 37 ∨ ¬ v 72 ∨ ¬ v 29 ∨ v 55 ∨ v 84 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u5x4 h.g9.c1441 (neg2 b81) b11 b55 b62
  have b28 : v 28 := u5x4 h.g13.c2739 (neg2 b81) b25 b55 b62
  have b91 : v 91 := u5x4 h.g32.c5743 (neg2 b69) b37 (neg2 b72) b84
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28)
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : v 61 := u5x3 h.g20.c3656 (neg2 b72) b37 b54 (neg2 b69)
  exact u4x4 h.g48.c8480 (neg2 b61) b35 b83 (neg2 b91)

theorem d8990 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u6x0 (d8863 v h) b36 (neg2 b81) b84 (neg2 b85) (neg2 b88)
  have b55 : ¬ v 55 := u6x0 (d8915 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x0 (d8935 v h) b84 (neg2 b81) b36 (neg2 b85)
  have b71 : ¬ v 71 := u6x0 (d8864 v h) b36 (neg2 b29) (neg2 b81) b84 (neg2 b85)
  have b72 : v 72 := u6x0 (d8950 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b37 : ¬ v 37 := u7x1 (d8949 v h) (neg2 b72) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b11 : ¬ v 11 := u6x0 (d8982 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b6 : v 6 := u6x0 (d8988 v h) b84 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6)
  have b62 : v 62 := u11x0 (d8989 v h) b34 b25 (neg2 b22) b11 b37 (neg2 b72) (neg2 b29) b55 b84 (neg2 b81)
  have b90 : v 90 := u4x3 h.g32.c5560 (neg2 b62) b37 (neg2 b72)
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  have b40 : v 40 := u5x2 h.g20.c3676 (neg2 b72) b37 (neg2 b62) b68
  have b54 : v 54 := u5x2 h.g20.c3658 (neg2 b72) b37 (neg2 b62) b68
  have b70 : v 70 := u4x3 h.g18.c3481 (neg2 b90) b34 (neg2 b54)
  have b82 : v 82 := u4x2 h.g43.c7805 (neg2 b54) b34 (neg2 b90)
  have b41 : v 41 := u4x2 h.g43.c7811 (neg2 b54) b34 (neg2 b90)
  have b48 : v 48 := u5x1 h.g45.c8048 (neg2 b70) b34 b84 (neg2 b90)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g38.c7089 b5 b71 (neg2 b82) b47

theorem d8991 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : v 44 := u4x3 h.g32.c5562 (neg2 b62) b37 (neg2 b72)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b35 : v 35 := u4x1 h.g17.c3312 (neg2 b84) b55 b34
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b69 : ¬ v 69 := u4x0 h.g32.c5749 b37 (neg2 b72) b91
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b63 : ¬ v 63 := u5x3 h.g26.c4387 (neg2 b81) b46 b55 b69
  have b48 : v 48 := u5x3 h.g26.c4390 (neg2 b81) b46 b55 b69
  have b50 : ¬ v 50 := u5x2 h.g7.c912 (neg2 b85) b1 b63 b7
  have b2 : ¬ v 2 := u4x0 h.g1.c115 (neg2 b44) (neg2 b6) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  exact u5x5 h.g32.c5614 (neg2 b64) b2 (neg2 b72) b37 b91

theorem d8992 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 32 ∨ ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b86 : ¬ v 86 := u4x3 h.g32.c5561 (neg2 b62) b37 (neg2 b72)
  have b90 : v 90 := u4x3 h.g32.c5560 (neg2 b62) b37 (neg2 b72)
  have b55 : v 55 := u12x0 (d8991 v h) b37 (neg2 b32) (neg2 b72) (neg2 b4) (neg2 b62) b34 (neg2 b6) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b41 : v 41 := u4x1 h.g44.c7838 (neg2 b55) b34 (neg2 b90)
  have b42 : v 42 := u4x3 h.g19.c3534 b36 (neg2 b55) (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  have b68 : v 68 := u5x4 h.g20.c3667 (neg2 b72) b37 (neg2 b55) (neg2 b62)
  have b65 : v 65 := u4x3 h.g19.c3559 b37 (neg2 b55) (neg2 b62)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g18.c3482 (neg2 b90) b34 (neg2 b68)
  have b13 : v 13 := u4x1 h.g9.c1313 (neg2 b76) b54 (neg2 b65)
  have b14 : v 14 := u4x0 h.g46.c8095 (neg2 b77) (neg2 b84) b86
  exact u4x4 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b14) (neg2 b42)

theorem d8993 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 42 ∨ v 71 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u4x4 h.g45.c8061 b7 b71 (neg2 b84) b49

theorem d8994 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 64 ∨ ¬ v 42 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 4 ∨ ¬ v 76 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b90 : ¬ v 90 := u4x3 h.g44.c7829 (neg2 b55) b41 (neg2 b76)
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  have b40 : v 40 := u4x1 h.g40.c7343 (neg2 b62) (neg2 b75) (neg2 b89)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b61 : v 61 := u4x2 h.g5.c650 (neg2 b75) b5 (neg2 b64)
  exact u4x4 h.g48.c8482 (neg2 b61) b35 (neg2 b84) b90

theorem d8995 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b42 : v 42 := u4x3 h.g19.c3534 b36 (neg2 b55) (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3533 b36 (neg2 b55) (neg2 b62)
  have b70 : v 70 := u5x4 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62)
  have b41 : v 41 := u11x0 (d8994 v h) (neg2 b64) (neg2 b42) (neg2 b75) (neg2 b55) (neg2 b32) (neg2 b4) (neg2 b76) (neg2 b62) b34 (neg2 b84)
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b48 : ¬ v 48 := u6x1 (d8993 v h) (neg2 b41) (neg2 b42) b71 (neg2 b6) (neg2 b84)
  have b74 : ¬ v 74 := u5x2 h.g36.c6665 (neg2 b55) b39 (neg2 b81) (neg2 b88)
  have b67 : v 67 := u4x3 h.g20.c3613 b39 (neg2 b55) (neg2 b62)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b26 : v 26 := u5x1 h.g41.c7474 (neg2 b67) (neg2 b75) (neg2 b82) b91
  have b33 : v 33 := u5x1 h.g17.c3265 (neg2 b82) (neg2 b54) b34 b69
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d8996 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 23 ∨ ¬ v 41 ∨ v 46 ∨ v 7 ∨ v 55 ∨ ¬ v 37 ∨ ¬ v 72 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b48 : ¬ v 48 := u6x1 (d8993 v h) (neg2 b41) (neg2 b42) b71 (neg2 b6) (neg2 b84)
  have b79 : ¬ v 79 := u4x2 h.g31.c5208 b23 (neg2 b72) b44
  have b69 : v 69 := u5x4 h.g26.c4390 (neg2 b81) b46 b55 b48
  have b13 : v 13 := u4x0 h.g42.c7608 (neg2 b76) b79 b48
  have b40 : v 40 := u4x1 h.g19.c3542 b36 (neg2 b62) (neg2 b69)
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b4) (neg2 b6) (neg2 b13)
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  have b58 : v 58 := u4x2 h.g4.c453 b2 (neg2 b50) b7
  have b65 : v 65 := u4x3 h.g23.c4048 b44 (neg2 b56) b48
  exact u5x5 h.g10.c1652 (neg2 b88) b11 b12 (neg2 b58) (neg2 b65)

theorem d8997 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 35 ∨ v 55 ∨ ¬ v 37 ∨ ¬ v 72 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b74 : ¬ v 74 := u5x2 h.g37.c6854 (neg2 b62) b39 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b27 : v 27 := u5x3 h.g13.c2745 (neg2 b81) b25 b55 b28
  have b23 : ¬ v 23 := u4x0 h.g3.c346 (neg2 b37) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u14x0 (d8996 v h) b23 (neg2 b41) b46 b7 b55 (neg2 b37) (neg2 b72) (neg2 b62) (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b40 : v 40 := u4x1 h.g20.c3624 b39 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b56 : v 56 := u5x2 h.g22.c3903 (neg2 b88) b39 (neg2 b62) b42
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b82 : ¬ v 82 := u5x3 h.g40.c7393 (neg2 b64) b5 (neg2 b75) b91
  have b48 : v 48 := u4x1 h.g44.c7851 (neg2 b56) (neg2 b76) b82
  have b44 : v 44 := u4x1 h.g32.c5394 (neg2 b56) (neg2 b72) b82
  exact u4x4 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b41) (neg2 b48)

theorem d8998 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 62 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b37 : v 37 := u11x0 (d8992 v h) (neg2 b32) (neg2 b72) (neg2 b4) (neg2 b62) b34 (neg2 b6) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b55 : ¬ v 55 := u9x0 (d8995 v h) (neg2 b32) (neg2 b62) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u4x1 h.g17.c3312 (neg2 b84) b55 b34
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b41 : ¬ v 41 := u11x0 (d8997 v h) (neg2 b35) b55 (neg2 b37) (neg2 b72) (neg2 b62) (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b63 : ¬ v 63 := u5x3 h.g26.c4387 (neg2 b81) b46 b55 b69
  have b54 : v 54 := u5x2 h.g21.c3766 (neg2 b76) b41 (neg2 b62) b68
  have b50 : ¬ v 50 := u5x2 h.g7.c912 (neg2 b85) b1 b63 b7
  have b5 : v 5 := u5x2 h.g7.c921 (neg2 b85) b1 b63 b7
  have b89 : v 89 := u5x4 h.g43.c7801 (neg2 b54) b34 (neg2 b76) b41
  have b70 : ¬ v 70 := u4x3 h.g22.c4007 b43 b50 b57
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  exact u5x5 h.g18.c3448 (neg2 b89) b33 (neg2 b54) b63 b70

theorem d8999 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b72 : ¬ v 72 := u8x0 (d8998 v h) (neg2 b62) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b11 : v 11 := u4x0 h.g35.c6467 b72 (neg2 b81) (neg2 b88)
  have b32 : ¬ v 32 := u7x1 (d8914 v h) b72 (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  exact u5x5 h.g9.c1306 (neg2 b76) b13 b54 b61 b68

theorem d9000 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 11 ∨ ¬ v 76 ∨ ¬ v 6 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u4x0 h.g35.c6458 b32 (neg2 b81) (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  exact u5x5 h.g9.c1306 (neg2 b76) b13 b54 b61 b68

theorem d9001 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u4x0 h.g35.c6467 b72 (neg2 b81) (neg2 b88)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b32 : v 32 := u6x0 (d9000 v h) (neg2 b11) (neg2 b76) (neg2 b6) (neg2 b81) (neg2 b88)
  have b29 : ¬ v 29 := u7x2 (d8914 v h) b72 (neg2 b32) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5111 b36 b29 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4544 b29 b36 (neg2 b85)
  have b18 : v 18 := u5x1 h.g11.c2089 (neg2 b81) b55 b62 b69
  exact u4x4 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b11) (neg2 b18)

theorem d9002 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 11 ∨ ¬ v 72 ∨ v 62 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5111 b36 b29 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g28.c4733 b36 b29 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b18 : ¬ v 18 := u6x3 (d8810 v h) b54 b61 (neg2 b11) (neg2 b72) b68
  exact u5x5 h.g11.c2089 (neg2 b81) b18 b55 b62 b69

theorem d9003 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 4 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u4x1 h.g17.c3306 (neg2 b84) b55 b62
  have b7 : v 7 := u4x1 h.g7.c876 (neg2 b84) b55 b62
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d9004 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 13 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 76 ∨ v 34 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  exact u4x4 h.g9.c1314 (neg2 b76) b13 b54 b14

theorem d9005 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 76 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u7x0 (d8999 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b72 : v 72 := u8x0 (d9001 v h) (neg2 b76) b62 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u7x0 (d9002 v h) (neg2 b11) (neg2 b72) b62 (neg2 b81) b36 (neg2 b85)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b71 : ¬ v 71 := u4x1 h.g27.c4508 b8 b36 (neg2 b85)
  have b4 : v 4 := u4x0 h.g34.c6440 b71 (neg2 b81) (neg2 b88)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b7 : ¬ v 7 := u8x0 (d9004 v h) b13 (neg2 b4) (neg2 b11) (neg2 b32) (neg2 b76) b34 (neg2 b84)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b14 : v 14 := u4x3 h.g8.c1098 b8 b50 b13
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  exact u4x4 h.g1.c186 (neg2 b11) (neg2 b32) (neg2 b14) (neg2 b35)

theorem d9006 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 4 ∨ ¬ v 22 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b26 : v 26 := u5x2 h.g14.c2757 (neg2 b81) b25 b62 b28
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b56 : v 56 := u5x2 h.g14.c2934 (neg2 b88) b25 b27 b28
  have b70 : ¬ v 70 := u5x4 h.g26.c4394 (neg2 b81) b46 (neg2 b56) b62
  have b69 : v 69 := u5x4 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b40 : v 40 := u4x1 h.g41.c7531 (neg2 b69) (neg2 b75) b91
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d9007 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 76 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : ¬ v 11 := u8x0 (d9005 v h) (neg2 b76) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b62 : ¬ v 62 := u7x0 (d8999 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b72 : v 72 := u8x0 (d9001 v h) (neg2 b76) b62 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : v 32 := u4x0 (d8937 v h) (neg2 b72) (neg2 b81) (neg2 b88)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u5x0 (d9003 v h) (neg2 b4) (neg2 b32) b62 (neg2 b84)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b7 : v 7 := u10x0 (d9006 v h) (neg2 b4) (neg2 b22) (neg2 b32) b62 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b69 : v 69 := u5x4 h.g13.c2755 (neg2 b81) b25 b26 b62
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  have b70 : v 70 := u5x4 h.g14.c2950 (neg2 b88) b25 b26 b27
  have b49 : v 49 := u4x1 h.g49.c8538 (neg2 b63) b35 (neg2 b84)
  have b48 : v 48 := u5x1 h.g25.c4253 (neg2 b76) b54 (neg2 b63) (neg2 b70)
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d9008 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u7x0 (d8999 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b11 : ¬ v 11 := u8x0 (d9005 v h) (neg2 b76) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : ¬ v 4 := u8x0 (d9007 v h) (neg2 b76) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  exact u5x5 h.g9.c1441 (neg2 b81) b11 b55 b62 b69

theorem d9009 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 62 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  have b55 : ¬ v 55 := u4x0 h.g28.c4724 b36 (neg2 b71) (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5102 b36 (neg2 b71) (neg2 b85)
  exact u5x5 h.g6.c793 (neg2 b81) b4 b55 b62 b69

theorem d9010 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 4 ∨ v 62 ∨ ¬ v 84 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x1 h.g7.c876 (neg2 b84) b55 b62
  have b14 : v 14 := u4x1 h.g9.c1524 (neg2 b84) b55 b62
  have b32 : ¬ v 32 := u5x2 (d9003 v h) b55 (neg2 b4) b62 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c18 (neg2 b4) (neg2 b7) (neg2 b14)
  exact u4x4 h.g35.c6485 b11 b32 (neg2 b81) (neg2 b88)

theorem d9011 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u7x0 (d8999 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d9009 v h) b62 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u6x0 (d9010 v h) (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b76 : ¬ v 76 := u7x0 (d9008 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b32 : v 32 := u4x1 h.g35.c6485 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u10x0 (d9006 v h) (neg2 b4) (neg2 b22) (neg2 b32) b62 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b26 : v 26 := u5x2 h.g13.c2755 (neg2 b81) b25 b62 b69
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d9012 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 32 ∨ v 13 ∨ ¬ v 11 ∨ ¬ v 4 ∨ v 34 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  exact u4x4 h.g9.c1341 (neg2 b77) b14 b54 b13

theorem d9013 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 13 ∨ ¬ v 11 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 76 ∨ v 62 ∨ v 34 ∨ ¬ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b7 : ¬ v 7 := u8x0 (d9012 v h) (neg2 b77) (neg2 b32) b13 (neg2 b11) (neg2 b4) b34 (neg2 b84)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  exact u4x4 h.g1.c186 (neg2 b11) (neg2 b32) (neg2 b14) (neg2 b35)

theorem d9014 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u7x0 (d8999 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b76 : ¬ v 76 := u7x0 (d9008 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u6x0 (d9009 v h) b62 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u6x0 (d9010 v h) (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b11 : v 11 := u7x0 (d9011 v h) b34 (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b13 : ¬ v 13 := u4x3 h.g0.c17 (neg2 b4) (neg2 b11) (neg2 b6)
  have b32 : ¬ v 32 := u11x0 (d9013 v h) b13 (neg2 b11) (neg2 b55) (neg2 b4) b76 b62 b34 (neg2 b84) b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b39 : v 39 := u5x1 h.g36.c6674 (neg2 b55) b32 (neg2 b81) (neg2 b88)
  have b40 : v 40 := u5x1 h.g21.c3745 (neg2 b75) (neg2 b55) b61 b68
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  exact u4x4 h.g1.c205 (neg2 b11) (neg2 b39) (neg2 b12) (neg2 b40)

theorem d9015 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u6x0 (d9014 v h) (neg2 b6) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u4x1 h.g0.c80 (neg2 b4) (neg2 b6) (neg2 b34)
  have b11 : v 11 := u4x0 h.g35.c6485 b32 (neg2 b81) (neg2 b88)
  have b18 : v 18 := u4x0 h.g35.c6512 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b72 : ¬ v 72 := u4x1 (d8937 v h) b32 (neg2 b81) (neg2 b88)
  have b73 : ¬ v 73 := u6x0 (d8952 v h) (neg2 b18) (neg2 b4) b61 b68 (neg2 b11)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  exact u4x4 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b11) (neg2 b18)

theorem d9016 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  have b62 : v 62 := u6x1 (d9009 v h) b4 (neg2 b81) b36 (neg2 b88) (neg2 b85)
  exact u4x4 h.g30.c4913 (neg2 b62) b36 (neg2 b71) (neg2 b85)

theorem d9018 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 13 ∨ v 1 ∨ ¬ v 11 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b7 : v 7 := u5x4 h.g7.c927 (neg2 b85) b1 b5 b6
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7)
  exact u4x4 h.g9.c1530 (neg2 b84) b14 b55 b13

theorem d9019 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 34 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g1.c171 (neg2 b29) (neg2 b11) (neg2 b32)
  have b13 : ¬ v 13 := u4x2 h.g1.c185 (neg2 b11) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u10x0 (d9018 v h) b13 b1 (neg2 b11) (neg2 b62) b6 (neg2 b4) (neg2 b84) b36 (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b4) (neg2 b11) (neg2 b5)
  have b64 : v 64 := u4x3 h.g8.c1114 b8 b12 b13
  have b14 : v 14 := u5x4 h.g9.c1575 (neg2 b85) b8 b12 b13
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b50 : ¬ v 50 := u4x2 h.g5.c674 (neg2 b76) b6 (neg2 b64)
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b35 : ¬ v 35 := u4x3 h.g1.c186 (neg2 b11) (neg2 b32) (neg2 b14)
  have b49 : v 49 := u4x1 h.g48.c8349 (neg2 b56) b35 (neg2 b84)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b89 : v 89 := u4x3 h.g47.c8293 (neg2 b54) b35 (neg2 b84)
  have b63 : v 63 := u5x3 h.g18.c3450 (neg2 b89) b33 (neg2 b54) b35
  have b46 : ¬ v 46 := u4x1 h.g2.c228 (neg2 b11) (neg2 b14) (neg2 b49)
  exact u5x5 h.g26.c4396 (neg2 b81) b46 (neg2 b56) (neg2 b63) b69

theorem d9020 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : ¬ v 54 := u4x0 h.g36.c6647 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d9021 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 34 ∨ ¬ v 62 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9020 v h) (neg2 b76) b6 (neg2 b81) (neg2 b88)
  have b11 : ¬ v 11 := u10x1 (d9019 v h) (neg2 b32) (neg2 b34) (neg2 b62) b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b7 : v 7 := u4x3 h.g5.c666 (neg2 b76) b6 b54
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b28 : v 28 := u4x3 h.g13.c2610 (neg2 b76) b27 b54
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b70 : v 70 := u9x0 (d8984 v h) (neg2 b7) (neg2 b28) b27 b6 b25 b1 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u5x3 h.g17.c3308 (neg2 b84) b35 b55 (neg2 b68)
  have b69 : v 69 := u5x4 h.g13.c2743 (neg2 b81) b25 b55 b27
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b48 : v 48 := u4x1 h.g25.c4256 (neg2 b76) b54 (neg2 b70)
  have b41 : v 41 := u5x1 h.g21.c3767 (neg2 b76) b54 (neg2 b62) (neg2 b69)
  have b47 : v 47 := u5x1 h.g24.c4223 (neg2 b75) b54 b61 (neg2 b70)
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9022 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 68 ∨ ¬ v 54 ∨ v 27 ∨ v 25 ∨ ¬ v 32 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b7 : v 7 := u4x1 h.g7.c882 (neg2 b84) b55 b6
  have b69 : v 69 := u5x4 h.g13.c2743 (neg2 b81) b25 b55 b27
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b61 : ¬ v 61 := u5x3 h.g17.c3317 (neg2 b84) b35 (neg2 b54) (neg2 b68)
  have b91 : ¬ v 91 := u4x3 h.g47.c8294 (neg2 b54) b35 (neg2 b84)
  have b48 : v 48 := u4x1 h.g25.c4265 (neg2 b76) (neg2 b56) (neg2 b70)
  have b47 : v 47 := u5x1 h.g24.c4232 (neg2 b75) (neg2 b56) b61 (neg2 b70)
  have b41 : v 41 := u4x1 h.g45.c8017 (neg2 b69) (neg2 b76) b91
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d9023 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 54 ∨ v 27 ∨ v 25 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b50 : ¬ v 50 := u4x2 h.g5.c674 (neg2 b76) b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g47.c8340 (neg2 b56) (neg2 b77) (neg2 b84)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b55 : v 55 := u5x2 h.g13.c2743 (neg2 b81) b25 b27 b69
  have b70 : v 70 := u5x4 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62)
  have b48 : v 48 := u4x1 h.g25.c4265 (neg2 b76) (neg2 b56) (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g47.c8294 (neg2 b54) b35 (neg2 b84)
  exact u5x5 h.g44.c7882 (neg2 b64) b6 (neg2 b76) b41 b91

theorem d9024 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 62 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9020 v h) (neg2 b76) b6 (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b11 : ¬ v 11 := u10x1 (d9019 v h) (neg2 b32) (neg2 b34) (neg2 b62) b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b74 : ¬ v 74 := u4x1 h.g35.c6476 b11 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b54 : v 54 := u7x0 (d9021 v h) (neg2 b34) (neg2 b62) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b64 : ¬ v 64 := u12x0 (d9023 v h) (neg2 b54) b27 b25 (neg2 b34) b1 (neg2 b62) b6 (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b68 : ¬ v 68 := u13x1 (d9022 v h) b64 (neg2 b54) b27 b25 (neg2 b32) (neg2 b62) b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  exact u4x4 h.g5.c673 (neg2 b76) b6 (neg2 b50) b68

theorem d9025 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 34 ∨ ¬ v 32 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u4x2 h.g30.c4922 (neg2 b62) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b50 : ¬ v 50 := u5x2 h.g7.c918 (neg2 b85) b1 b6 b7
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b48 : v 48 := u5x3 h.g26.c4399 (neg2 b81) b46 (neg2 b56) b69
  have b41 : v 41 := u5x3 h.g44.c7891 (neg2 b64) b6 b34 b91
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d9026 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9020 v h) (neg2 b76) b6 (neg2 b81) (neg2 b88)
  have b34 : ¬ v 34 := u6x0 (d9024 v h) (neg2 b62) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u10x0 (d9025 v h) b34 (neg2 b32) (neg2 b62) b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  exact u4x4 h.g19.c3532 b36 (neg2 b55) (neg2 b62) b64

theorem d9027 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 5 ∨ ¬ v 57 ∨ v 1 ∨ v 34 ∨ ¬ v 75 ∨ v 62 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u5x0 h.g7.c865 b6 b5 b62 b69
  have b78 : ¬ v 78 := u5x0 h.g6.c736 b1 b5 b6 b69
  have b90 : v 90 := u5x4 h.g39.c7201 (neg2 b57) b5 (neg2 b75) b83
  exact u4x4 h.g42.c7589 b6 b34 b78 (neg2 b90)

theorem d9028 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 76 ∨ ¬ v 72 ∨ ¬ v 32 ∨ v 34 ∨ ¬ v 55 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b7 : v 7 := u4x3 h.g5.c666 (neg2 b76) b6 b54
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  have b70 : v 70 := u5x4 h.g7.c925 (neg2 b85) b1 b5 b6
  have b48 : v 48 := u4x1 h.g25.c4256 (neg2 b76) b54 (neg2 b70)
  have b69 : v 69 := u8x0 (d9027 v h) b5 (neg2 b57) b1 b34 (neg2 b75) b62 b6
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  have b49 : v 49 := u4x1 h.g49.c8538 (neg2 b63) b35 (neg2 b84)
  have b47 : v 47 := u4x1 h.g24.c4244 (neg2 b75) (neg2 b63) (neg2 b70)
  have b44 : v 44 := u5x1 h.g24.c4145 (neg2 b72) b54 (neg2 b63) (neg2 b70)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b30 : ¬ v 30 := u4x0 h.g3.c408 (neg2 b44) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u4x0 h.g4.c430 (neg2 b44) (neg2 b41) (neg2 b48)
  have b91 : ¬ v 91 := u5x4 h.g47.c8321 (neg2 b55) b42 b35 (neg2 b84)
  exact u4x4 h.g32.c5731 (neg2 b68) b30 b37 b91

theorem d9029 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 32 ∨ v 34 ∨ ¬ v 55 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u5x4 h.g26.c4394 (neg2 b81) b46 (neg2 b56) b62
  have b69 : v 69 := u5x4 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3530 b36 (neg2 b55) (neg2 b69)
  exact u5x5 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84) b90

theorem d9030 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 34 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u5x0 (d9026 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u6x0 (d9010 v h) (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b72 : v 72 := u7x0 (d8914 v h) (neg2 b32) (neg2 b29) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b54 : ¬ v 54 := u11x0 (d9029 v h) (neg2 b32) b34 (neg2 b55) b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b76 : ¬ v 76 := u12x1 (d9028 v h) b54 (neg2 b72) (neg2 b32) b34 (neg2 b55) b62 b6 (neg2 b4) (neg2 b84) b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b46 : v 46 := u5x1 h.g26.c4393 (neg2 b81) (neg2 b56) b62 b69
  have b7 : v 7 := u5x1 h.g5.c692 (neg2 b77) b54 b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d9031 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 81 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : v 11 := u4x0 h.g35.c6485 b32 (neg2 b81) (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6836 b32 (neg2 b81) (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7025 b32 (neg2 b81) (neg2 b88)
  have b39 : v 39 := u5x1 h.g36.c6674 (neg2 b55) b32 (neg2 b81) (neg2 b88)
  have b40 : v 40 := u5x1 h.g21.c3745 (neg2 b75) (neg2 b55) b61 b68
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  exact u4x4 h.g1.c205 (neg2 b11) (neg2 b39) (neg2 b12) (neg2 b40)

theorem d9032 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 34 ∨ ¬ v 32 ∨ ¬ v 55 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  have b69 : v 69 := u5x4 h.g26.c4393 (neg2 b81) b46 (neg2 b56) b62
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4264 b48 (neg2 b56) b68
  have b57 : v 57 := u4x2 h.g19.c3530 b36 (neg2 b55) (neg2 b69)
  exact u5x5 h.g29.c4763 (neg2 b57) b1 b76 b83 (neg2 b85)

theorem d9033 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 77 ∨ ¬ v 68 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 32 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u4x2 h.g7.c900 (neg2 b84) b7 b6
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  exact u4x4 h.g44.c7851 (neg2 b56) b48 (neg2 b76) b82

theorem d9034 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u5x0 (d9026 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u6x0 (d9010 v h) (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9031 v h) (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b34 : v 34 := u6x1 (d9030 v h) (neg2 b32) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u11x0 (d9032 v h) (neg2 b34) (neg2 b32) (neg2 b55) b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3530 b36 (neg2 b55) (neg2 b69)
  have b41 : v 41 := u4x2 h.g19.c3536 b36 (neg2 b55) (neg2 b69)
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b49 : v 49 := u4x1 h.g49.c8529 (neg2 b63) (neg2 b77) (neg2 b84)
  have b74 : ¬ v 74 := u5x2 h.g36.c6665 (neg2 b55) b39 (neg2 b81) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b7 : v 7 := u13x0 (d9033 v h) (neg2 b49) (neg2 b76) (neg2 b77) (neg2 b68) (neg2 b34) b1 (neg2 b32) b62 b6 (neg2 b4) (neg2 b84) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b54 : ¬ v 54 := u5x2 h.g17.c3314 (neg2 b84) b35 b62 (neg2 b68)
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b67 : ¬ v 67 := u4x3 h.g13.c2609 (neg2 b76) b27 b54
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b56 : ¬ v 56 := u4x1 h.g23.c4099 b46 (neg2 b63) b67
  have b61 : v 61 := u4x2 h.g21.c3755 (neg2 b75) b40 (neg2 b69)
  have b91 : v 91 := u4x3 h.g41.c7531 (neg2 b69) b40 (neg2 b75)
  exact u4x4 h.g19.c3498 (neg2 b91) b35 b56 (neg2 b61)

theorem d9035 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 76 ∨ v 69 ∨ ¬ v 68 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 32 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b33 : v 33 := u5x2 h.g17.c3322 (neg2 b84) b35 b62 b69
  have b54 : ¬ v 54 := u5x2 h.g17.c3314 (neg2 b84) b35 b62 (neg2 b68)
  have b56 : ¬ v 56 := u5x2 h.g26.c4393 (neg2 b81) b46 b62 b69
  have b47 : v 47 := u5x2 h.g26.c4402 (neg2 b81) b46 b62 b69
  have b70 : v 70 := u5x4 h.g7.c907 (neg2 b85) b1 b56 b6
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  exact u4x4 h.g25.c4256 (neg2 b76) b48 b54 (neg2 b70)

theorem d9036 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 57 ∨ v 69 ∨ ¬ v 68 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 32 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : ¬ v 7 := u14x0 (d9035 v h) (neg2 b49) (neg2 b76) b69 (neg2 b68) (neg2 b34) b1 (neg2 b32) b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b54 : v 54 := u5x2 h.g5.c663 (neg2 b76) b6 (neg2 b57) b7
  have b46 : v 46 := u5x1 h.g26.c4393 (neg2 b81) (neg2 b56) b62 b69
  have b35 : v 35 := u4x1 h.g17.c3315 (neg2 b84) (neg2 b54) b62
  exact u4x4 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35) (neg2 b49)

theorem d9037 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ ¬ v 68 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 32 ∨ v 71 ∨ v 62 ∨ v 6 ∨ ¬ v 4 ∨ ¬ v 84 ∨ ¬ v 81 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b49 : ¬ v 49 := u14x0 (d9036 v h) (neg2 b76) (neg2 b57) b69 (neg2 b68) (neg2 b34) b1 (neg2 b32) b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) (neg2 b85)
  have b47 : v 47 := u5x2 h.g26.c4483 (neg2 b84) b49 b62 b69
  have b7 : v 7 := u4x0 h.g45.c8061 b71 (neg2 b84) b49
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b33 : v 33 := u5x2 h.g17.c3322 (neg2 b84) b35 b62 b69
  have b54 : ¬ v 54 := u5x2 h.g17.c3314 (neg2 b84) b35 b62 (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  exact u4x4 h.g25.c4257 (neg2 b76) b48 b54 b49

theorem d9038 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 36 ∨ ¬ v 85 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u5x0 (d8990 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b4 : v 4 := u5x0 (d9016 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u6x1 (d9015 v h) (neg2 b4) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b62 : ¬ v 62 := u5x0 (d9026 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b55 : v 55 := u6x0 (d9010 v h) (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b32 : v 32 := u5x0 (d9031 v h) (neg2 b75) (neg2 b55) (neg2 b81) (neg2 b88)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b34 : v 34 := u6x1 (d9030 v h) (neg2 b32) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u11x0 (d9032 v h) (neg2 b34) (neg2 b32) (neg2 b55) b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b69 : ¬ v 69 := u5x0 (d9034 v h) (neg2 b81) b36 (neg2 b88) (neg2 b85)
  have b57 : ¬ v 57 := u14x0 (d9037 v h) b69 (neg2 b68) (neg2 b34) b1 (neg2 b32) b71 b62 b6 (neg2 b4) (neg2 b84) (neg2 b81) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b5 : v 5 := u5x2 h.g7.c926 (neg2 b85) b1 b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b46 : v 46 := u5x1 h.g26.c4393 (neg2 b81) (neg2 b56) b62 b69
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : ¬ v 35 := u4x2 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b49)
  exact u4x4 h.g17.c3324 (neg2 b84) b35 b33 b62

theorem d9039 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 84 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b5 : v 5 := u5x2 h.g7.c926 (neg2 b85) b1 b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d9040 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 49 ∨ v 69 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b78 : ¬ v 78 := u5x0 h.g25.c4312 b43 (neg2 b56) b62 b69
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d9041 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 69 ∨ ¬ v 57 ∨ v 1 ∨ ¬ v 75 ∨ v 71 ∨ v 6 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u5x0 h.g7.c865 b6 b5 b62 b69
  have b78 : ¬ v 78 := u5x0 h.g6.c736 b1 b5 b6 b69
  have b90 : v 90 := u5x4 h.g39.c7201 (neg2 b57) b5 (neg2 b75) b83
  exact u4x4 h.g42.c7571 b6 b71 b78 (neg2 b90)

theorem d9042 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 57 ∨ ¬ v 84 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u8x0 (d9041 v h) b69 (neg2 b57) b1 (neg2 b75) b71 b6 b62
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : ¬ v 49 := u10x1 (d9040 v h) (neg2 b35) b69 b71 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  exact u4x4 h.g45.c8061 b7 b71 (neg2 b84) b49

theorem d9043 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 90 ∨ ¬ v 22 ∨ ¬ v 60 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b26 : ¬ v 26 := u4x2 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b33)
  exact u5x5 h.g39.c7288 (neg2 b60) b26 (neg2 b75) b40 b90

theorem d9044 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b57 : v 57 := u9x0 (d9039 v h) (neg2 b84) (neg2 b55) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b85)
  have b69 : v 69 := u11x0 (d9042 v h) (neg2 b57) (neg2 b84) (neg2 b75) b71 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3536 b36 (neg2 b55) (neg2 b69)
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b49 : v 49 := u4x1 h.g49.c8529 (neg2 b63) (neg2 b77) (neg2 b84)
  have b74 : ¬ v 74 := u4x2 h.g36.c6668 (neg2 b55) b39 (neg2 b88)
  have b60 : v 60 := u4x2 h.g20.c3611 b39 (neg2 b55) (neg2 b69)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b33 : ¬ v 33 := u8x0 (d9043 v h) b90 (neg2 b22) (neg2 b60) (neg2 b41) (neg2 b75) (neg2 b29) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  exact u4x4 h.g17.c3324 (neg2 b84) b35 b33 b62

theorem d9045 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 35 ∨ v 90 ∨ ¬ v 77 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  exact u4x4 h.g48.c8485 (neg2 b61) b35 b42 b90

theorem d9046 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ ¬ v 48 ∨ v 90 ∨ ¬ v 63 ∨ ¬ v 41 ∨ ¬ v 77 ∨ ¬ v 55 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b42 : v 42 := u5x0 (d9045 v h) b35 b90 (neg2 b77) (neg2 b55)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b54 : v 54 := u4x2 h.g25.c4281 (neg2 b77) b49 (neg2 b63)
  exact u4x4 h.g47.c8292 (neg2 b54) b35 b82 b49

theorem d9047 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u9x0 (d9044 v h) (neg2 b55) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3536 b36 (neg2 b55) (neg2 b69)
  have b63 : v 63 := u5x3 h.g21.c3827 (neg2 b85) b36 (neg2 b55) (neg2 b69)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : ¬ v 74 := u4x2 h.g36.c6668 (neg2 b55) b39 (neg2 b88)
  have b60 : v 60 := u4x2 h.g20.c3611 b39 (neg2 b55) (neg2 b69)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b33 : ¬ v 33 := u8x0 (d9043 v h) b90 (neg2 b22) (neg2 b60) (neg2 b41) (neg2 b75) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u9x0 (d9046 v h) b33 (neg2 b48) b90 (neg2 b63) (neg2 b41) (neg2 b77) (neg2 b55) b62
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d9048 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 69 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b49 : ¬ v 49 := u10x1 (d9040 v h) (neg2 b35) b69 b71 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b42 : v 42 := u4x2 h.g45.c8064 b7 b71 b49
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b43 : v 43 := u5x1 h.g25.c4314 (neg2 b78) (neg2 b56) b62 b49
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d9049 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 69 ∨ ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b35 : ¬ v 35 := u9x0 (d9048 v h) b69 b71 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b70 : v 70 := u5x4 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b41
  have b48 : v 48 := u4x3 h.g42.c7578 b6 b71 b41
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b5 : v 5 := u5x2 h.g7.c926 (neg2 b85) b1 b6 (neg2 b64)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b63 : ¬ v 63 := u4x2 h.g23.c4100 b46 (neg2 b56) (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4016 b43 (neg2 b56) (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  exact u5x5 h.g44.c7822 (neg2 b55) b41 (neg2 b76) b82 b89

theorem d9050 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 78 ∨ ¬ v 56 ∨ ¬ v 48 ∨ v 90 ∨ ¬ v 41 ∨ v 35 ∨ v 84 ∨ ¬ v 55 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b49 : v 49 := u4x1 h.g47.c8346 (neg2 b56) b35 b82
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b89 : v 89 := u5x4 h.g47.c8317 (neg2 b55) b42 b35 b82
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b7 : v 7 := u5x1 h.g48.c8377 (neg2 b57) b35 b42 b90
  have b47 : v 47 := u8x0 (d8889 v h) (neg2 b89) (neg2 b55) (neg2 b4) b84 b36 (neg2 b88) (neg2 b85)
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d9051 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 35 ∨ v 69 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d9052 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 82 ∨ v 43 ∨ ¬ v 48 ∨ v 90 ∨ ¬ v 41 ∨ v 35 ∨ v 69 ∨ v 84 ∨ ¬ v 55 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u5x0 h.g25.c4312 b43 (neg2 b56) b62 b69
  exact u13x13 (d9050 v h) b82 b78 (neg2 b56) (neg2 b48) b90 (neg2 b41) b35 b84 (neg2 b55) (neg2 b4) b36 (neg2 b88) (neg2 b85)

theorem d9053 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g28.c4724 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b84 : ¬ v 84 := u9x0 (d9044 v h) (neg2 b55) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u9x0 (d9047 v h) (neg2 b55) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b35 : ¬ v 35 := u9x0 (d9048 v h) b69 b71 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  have b41 : v 41 := u9x0 (d9049 v h) b69 (neg2 b55) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b85)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : ¬ v 74 := u4x2 h.g36.c6668 (neg2 b55) b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b82 : ¬ v 82 := u6x0 (d9051 v h) b35 b69 (neg2 b32) b62 (neg2 b4)
  have b56 : ¬ v 56 := u15x0 (d9052 v h) b82 b43 (neg2 b48) b90 (neg2 b41) b35 b69 b84 (neg2 b55) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b7 : v 7 := u5x4 h.g7.c909 (neg2 b85) b1 b56 b6
  have b64 : ¬ v 64 := u5x4 h.g7.c908 (neg2 b85) b1 b56 b6
  have b70 : v 70 := u5x4 h.g7.c907 (neg2 b85) b1 b56 b6
  have b28 : v 28 := u5x4 h.g14.c2934 (neg2 b88) b25 b56 b27
  have b67 : ¬ v 67 := u5x4 h.g14.c2933 (neg2 b88) b25 b56 b27
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b60 : v 60 := u4x2 h.g20.c3610 b39 (neg2 b55) b67
  have b5 : v 5 := u8x0 (d9041 v h) b69 (neg2 b57) b1 (neg2 b75) b71 b6 b62
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u5x5 h.g39.c7288 (neg2 b60) b26 (neg2 b75) b40 b90

theorem d9054 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 67 ∨ ¬ v 28 ∨ ¬ v 70 ∨ ¬ v 7 ∨ v 90 ∨ ¬ v 48 ∨ v 39 ∨ ¬ v 41 ∨ v 83 ∨ v 84 ∨ ¬ v 32 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b47 : v 47 := u4x1 h.g42.c7563 (neg2 b70) b33 b84
  have b60 : ¬ v 60 := u5x0 h.g39.c7291 b26 b33 b83 b90
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  exact u4x4 h.g20.c3619 b39 b40 b60 b67

theorem d9055 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 71 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 83 ∨ v 84 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b7 : v 7 := u5x4 h.g7.c909 (neg2 b85) b1 b56 b6
  have b64 : ¬ v 64 := u5x4 h.g7.c908 (neg2 b85) b1 b56 b6
  have b70 : v 70 := u5x4 h.g7.c907 (neg2 b85) b1 b56 b6
  have b74 : ¬ v 74 := u5x2 h.g38.c7073 (neg2 b70) b46 b39 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b28 : v 28 := u5x4 h.g14.c2934 (neg2 b88) b25 b56 b27
  have b67 : ¬ v 67 := u5x4 h.g14.c2933 (neg2 b88) b25 b56 b27
  have b5 : ¬ v 5 := u13x0 (d9054 v h) b67 (neg2 b28) (neg2 b70) (neg2 b7) b90 (neg2 b48) b39 (neg2 b41) b83 b84 (neg2 b32) (neg2 b4)
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b57 : ¬ v 57 := u5x0 h.g39.c7210 b5 b33 b83 b90
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d9056 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 82 ∨ v 35 ∨ v 83 ∨ v 84 ∨ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b56 : v 56 := u14x0 (d9055 v h) b71 b78 (neg2 b29) (neg2 b48) (neg2 b41) b83 b84 (neg2 b32) (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b75 : v 75 := u5x2 h.g36.c6680 (neg2 b56) b46 b82 (neg2 b88)
  have b49 : v 49 := u4x1 h.g47.c8346 (neg2 b56) b35 b82
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b40 : v 40 := u4x1 h.g21.c3756 (neg2 b75) b61 b42
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b68 : ¬ v 68 := u9x0 (d8940 v h) b47 (neg2 b75) b1 (neg2 b32) b55 (neg2 b4) b84 (neg2 b85)
  exact u4x4 h.g24.c4240 (neg2 b75) b47 b61 b68

theorem d9057 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 35 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b82 : ¬ v 82 := u6x0 (d9051 v h) b35 b69 (neg2 b32) b62 (neg2 b4)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b71 : v 71 := u16x0 (d9056 v h) b78 (neg2 b29) (neg2 b48) (neg2 b41) b82 b35 b83 b84 b55 (neg2 b32) (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4772 b1 (neg2 b71) b83 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4583 b1 (neg2 b71) b82 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4961 b1 (neg2 b71) b84 (neg2 b85)
  exact u4x4 h.g22.c4006 b43 b50 b57 b64

theorem d9058 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 41 ∨ v 35 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b82 : ¬ v 82 := u6x0 (d9051 v h) b35 b69 (neg2 b32) b62 (neg2 b4)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u12x0 (d9057 v h) (neg2 b48) (neg2 b41) b35 b69 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b76 : ¬ v 76 := u5x0 h.g5.c658 b6 b54 b61 b68
  have b63 : ¬ v 63 := u5x0 h.g37.c6875 b46 b76 b39 (neg2 b88)
  have b56 : v 56 := u5x2 h.g17.c3333 (neg2 b85) b29 b63 b35
  have b33 : v 33 := u5x2 h.g18.c3351 (neg2 b85) b29 b63 b35
  have b75 : v 75 := u5x2 h.g36.c6680 (neg2 b56) b46 b82 (neg2 b88)
  have b47 : v 47 := u5x1 h.g24.c4231 (neg2 b75) (neg2 b56) b61 b68
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9059 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 48 ∨ v 69 ∨ v 84 ∨ v 55 ∨ v 6 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d9060 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 82 ∨ v 69 ∨ v 55 ∨ v 6 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b29 : v 29 := u9x0 (d9059 v h) b48 b69 b84 b55 b6 b62 b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b57 : ¬ v 57 := u5x0 h.g29.c4772 b1 (neg2 b71) b83 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4583 b1 (neg2 b71) b82 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4961 b1 (neg2 b71) b84 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d9061 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 1 ∨ v 82 ∨ v 83 ∨ v 84 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u5x0 h.g29.c4772 b1 (neg2 b71) b83 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4583 b1 (neg2 b71) b82 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4961 b1 (neg2 b71) b84 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d9062 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 57 ∨ v 61 ∨ v 43 ∨ v 1 ∨ v 41 ∨ v 46 ∨ v 82 ∨ v 35 ∨ v 84 ∨ v 6 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b56 : ¬ v 56 := u4x1 h.g23.c4015 b43 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b47 : v 47 := u4x1 h.g23.c4024 b43 b57 b64
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b42 : v 42 := u5x4 h.g21.c3825 (neg2 b85) b36 b56 b41
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b77 : v 77 := u5x2 h.g38.c7058 (neg2 b70) b46 b84 (neg2 b88)
  have b54 : v 54 := u5x2 h.g25.c4277 (neg2 b77) b49 b61 (neg2 b70)
  exact u4x4 h.g47.c8292 (neg2 b54) b35 b82 b49

theorem d9063 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 61 ∨ v 43 ∨ v 1 ∨ v 41 ∨ v 46 ∨ v 82 ∨ v 35 ∨ v 84 ∨ v 55 ∨ v 6 ∨ ¬ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b64 : v 64 := u14x0 (d9062 v h) b57 b61 b43 b1 b41 b46 b82 b35 b84 b6 b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c908 (neg2 b85) b1 b6 (neg2 b64)
  have b50 : ¬ v 50 := u5x2 h.g7.c917 (neg2 b85) b1 b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g47.c8337 (neg2 b56) (neg2 b77) b82
  have b75 : v 75 := u5x2 h.g36.c6680 (neg2 b56) b46 b82 (neg2 b88)
  have b70 : ¬ v 70 := u4x3 h.g23.c4016 b43 (neg2 b56) b57
  have b42 : v 42 := u4x3 h.g19.c3522 b36 b50 b57
  have b40 : v 40 := u5x2 h.g22.c3841 (neg2 b85) b36 b41 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b68 : ¬ v 68 := u9x0 (d8940 v h) b47 (neg2 b75) b1 (neg2 b32) b55 (neg2 b4) b84 (neg2 b85)
  exact u4x4 h.g24.c4240 (neg2 b75) b47 b61 b68

theorem d9064 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 76 ∨ ¬ v 57 ∨ v 41 ∨ v 82 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u5x2 h.g5.c662 (neg2 b76) b6 (neg2 b57) (neg2 b64)
  have b91 : v 91 := u5x4 h.g44.c7882 (neg2 b64) b6 (neg2 b76) b41
  exact u4x4 h.g47.c8291 (neg2 b54) b35 b82 (neg2 b91)

theorem d9065 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 35 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : ¬ v 82 := u6x0 (d9051 v h) b35 b69 (neg2 b32) b62 (neg2 b4)
  have b48 : v 48 := u10x0 (d9060 v h) b82 b69 b55 b6 (neg2 b32) b62 (neg2 b4) b36 (neg2 b85)
  have b41 : ¬ v 41 := u11x1 (d9058 v h) (neg2 b48) b35 b69 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b71 : ¬ v 71 := u7x0 (d9061 v h) b1 b82 b83 b84 b36 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b57 : v 57 := u16x0 (d9063 v h) b61 b43 b1 b41 b46 b82 b35 b84 b55 b6 (neg2 b32) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b64 : ¬ v 64 := u7x0 (d9064 v h) (neg2 b76) (neg2 b57) b41 b82 b35 b6
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b68 : v 68 := u5x4 h.g5.c670 (neg2 b76) b6 (neg2 b50) (neg2 b57)
  have b89 : v 89 := u5x4 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b82
  have b5 : v 5 := u8x0 (d9041 v h) b69 (neg2 b57) b1 (neg2 b75) b71 b6 b62
  have b33 : v 33 := u4x1 h.g41.c7508 (neg2 b68) b84 (neg2 b89)
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d9066 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b82 : ¬ v 82 := u6x0 (d9051 v h) b35 b69 (neg2 b32) b62 (neg2 b4)
  have b48 : v 48 := u10x0 (d9060 v h) b82 b69 b55 b6 (neg2 b32) b62 (neg2 b4) b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u10x0 (d9065 v h) b35 b69 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  have b76 : ¬ v 76 := u4x0 h.g5.c664 b6 b54 b68
  have b63 : ¬ v 63 := u5x0 h.g37.c6869 b46 b76 b83 (neg2 b88)
  have b56 : v 56 := u5x2 h.g17.c3333 (neg2 b85) b29 b63 b35
  have b33 : v 33 := u5x2 h.g18.c3351 (neg2 b85) b29 b63 b35
  have b75 : v 75 := u5x2 h.g36.c6680 (neg2 b56) b46 b82 (neg2 b88)
  have b47 : v 47 := u5x1 h.g24.c4231 (neg2 b75) (neg2 b56) b61 b68
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9067 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 61 ∨ v 49 ∨ v 7 ∨ v 69 ∨ v 84 ∨ v 55 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4706 b29 b36 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g16.c3142 b29 b55 b62 b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3628 b36 b54 b61 b68
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d9068 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 82 ∨ ¬ v 35 ∨ v 83 ∨ v 69 ∨ v 84 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : v 71 := u9x2 (d9048 v h) (neg2 b35) b69 (neg2 b29) (neg2 b32) (neg2 b34) b62 (neg2 b4) (neg2 b85)
  exact u7x7 (d9061 v h) (neg2 b71) b1 b82 b83 b84 b36 (neg2 b85)

theorem d9069 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 35 ∨ v 69 ∨ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b35)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b48 : v 48 := u10x0 (d9060 v h) b82 b69 b55 b6 (neg2 b32) b62 (neg2 b4) b36 (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b29 : ¬ v 29 := u12x0 (d9068 v h) b82 (neg2 b35) b83 b69 b84 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4895 b29 b36 (neg2 b85)
  exact u10x10 (d9067 v h) b29 b61 b49 b7 b69 b84 b55 b62 b36 (neg2 b85)

theorem d9070 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 69 ∨ ¬ v 85 ∨ v 55 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : v 82 := u10x0 (d9069 v h) (neg2 b35) b69 b55 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b85)
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d9071 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b35 : v 35 := u9x0 (d9066 v h) b69 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  exact u9x9 (d9070 v h) (neg2 b35) b69 (neg2 b85) b55 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36

theorem d9072 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 1 ∨ v 71 ∨ ¬ v 77 ∨ ¬ v 69 ∨ v 55 ∨ v 6 ∨ v 62 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b78 : ¬ v 78 := u5x0 h.g6.c714 b1 b55 b62 b7
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  exact u5x5 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b83 b90

theorem d9073 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ v 78 ∨ v 83 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b69 : v 69 := u8x0 (d9071 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g31.c5096 (neg2 b69) b36 b84 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u9x0 (d9072 v h) b1 b71 (neg2 b77) (neg2 b69) b55 b6 b62 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b82 : v 82 := u16x5 (d9056 v h) b71 b78 (neg2 b29) (neg2 b48) (neg2 b41) b35 b83 b84 b55 (neg2 b32) (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b56 : v 56 := u14x0 (d9055 v h) b71 b78 (neg2 b29) (neg2 b48) (neg2 b41) b83 b84 (neg2 b32) (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  have b75 : v 75 := u5x2 h.g36.c6686 (neg2 b56) b46 b39 (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b33)
  exact u5x5 h.g39.c7201 (neg2 b57) b5 (neg2 b75) b83 b90

theorem d9074 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 78 ∨ v 83 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b69 : v 69 := u8x0 (d9071 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g31.c5096 (neg2 b69) b36 b84 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u9x0 (d9072 v h) b1 b71 (neg2 b77) (neg2 b69) b55 b6 b62 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b41 : ¬ v 41 := u11x0 (d9073 v h) (neg2 b57) b78 b83 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  have b54 : v 54 := u4x2 h.g21.c3770 (neg2 b76) b41 (neg2 b69)
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b63 : v 63 := u4x3 h.g19.c3504 (neg2 b91) b35 (neg2 b54)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  exact u4x4 h.g23.c4100 b46 (neg2 b56) (neg2 b63) (neg2 b70)

theorem d9075 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 83 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b69 : v 69 := u8x0 (d9071 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b71 : ¬ v 71 := u5x2 h.g31.c5096 (neg2 b69) b36 b84 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b57 : ¬ v 57 := u10x0 (d9074 v h) b78 b83 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3521 b36 b57 (neg2 b69)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b41 : v 41 := u5x3 h.g21.c3824 (neg2 b85) b36 b56 (neg2 b69)
  exact u14x14 (d9055 v h) b56 b71 b78 (neg2 b29) (neg2 b48) (neg2 b41) b83 b84 (neg2 b32) (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)

theorem d9076 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 78 ∨ v 83 ∨ v 35 ∨ v 1 ∨ ¬ v 69 ∨ v 84 ∨ v 55 ∨ v 6 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b43 : v 43 := u5x1 h.g25.c4304 (neg2 b78) b55 b62 (neg2 b70)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  have b82 : ¬ v 82 := u5x0 h.g16.c3252 b33 b55 b62 b35
  have b56 : ¬ v 56 := u4x1 h.g23.c4103 b46 b48 (neg2 b70)
  have b76 : ¬ v 76 := u5x2 h.g43.c7689 (neg2 b50) b6 b82 b48
  have b63 : v 63 := u5x3 h.g21.c3818 (neg2 b85) b36 b56 (neg2 b69)
  exact u5x5 h.g37.c6869 (neg2 b63) b46 b76 b83 (neg2 b88)

theorem d9077 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : v 69 := u8x0 (d9071 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g31.c5096 (neg2 b69) b36 b84 (neg2 b85)
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u9x0 (d9072 v h) b1 b71 (neg2 b77) (neg2 b69) b55 b6 b62 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b78 : v 78 := u9x0 (d9075 v h) b83 (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b50 : ¬ v 50 := u15x0 (d9076 v h) (neg2 b78) b83 b35 b1 (neg2 b69) b84 b55 b6 (neg2 b32) (neg2 b34) b62 b36 (neg2 b88) (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b74 : ¬ v 74 := u5x2 h.g38.c7040 (neg2 b69) b39 b84 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b90 : ¬ v 90 := u4x3 h.g42.c7652 b27 b74 b81
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : ¬ v 70 := u5x4 h.g25.c4304 (neg2 b78) b43 b55 b62
  have b49 : v 49 := u5x4 h.g25.c4305 (neg2 b78) b43 b55 b62
  have b28 : ¬ v 28 := u9x2 (d8984 v h) b70 (neg2 b7) b27 b6 b25 b1 (neg2 b88) (neg2 b85)
  have b53 : ¬ v 53 := u5x2 h.g14.c2941 (neg2 b88) b25 b27 b70
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b60 : ¬ v 60 := u5x0 h.g48.c8452 b28 b35 b83 b90
  exact u4x4 h.g20.c3603 b39 b53 b60 b42

theorem d9079 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 43 ∨ v 64 ∨ v 35 ∨ v 1 ∨ ¬ v 77 ∨ v 55 ∨ v 6 ∨ ¬ v 32 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b5 : v 5 := u5x2 h.g7.c925 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b57 : v 57 := u4x2 h.g23.c4015 b43 (neg2 b56) b64
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b63 : ¬ v 63 := u4x2 h.g23.c4018 b43 (neg2 b56) b64
  have b82 : ¬ v 82 := u5x0 h.g16.c3252 b33 b55 b62 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b54 : ¬ v 54 := u5x0 h.g47.c8281 b35 (neg2 b77) b82 b89
  have b68 : ¬ v 68 := u5x0 h.g41.c7498 b33 (neg2 b75) b84 b91
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d9080 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 76 ∨ ¬ v 70 ∨ v 64 ∨ ¬ v 48 ∨ v 35 ∨ ¬ v 69 ∨ v 84 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b63 : ¬ v 63 := u4x2 h.g23.c4018 b43 (neg2 b56) b64
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b40 : v 40 := u5x2 h.g21.c3836 (neg2 b85) b36 b63 (neg2 b69)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  exact u4x4 h.g45.c8017 (neg2 b69) b41 (neg2 b76) b91

theorem d9081 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 70 ∨ v 64 ∨ ¬ v 48 ∨ ¬ v 83 ∨ v 35 ∨ ¬ v 69 ∨ v 84 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b74 : ¬ v 74 := u5x2 h.g38.c7067 (neg2 b70) b46 b84 (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b56 : ¬ v 56 := u11x0 (d9080 v h) (neg2 b76) (neg2 b70) b64 (neg2 b48) b35 (neg2 b69) b84 (neg2 b34) b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3818 (neg2 b85) b36 b56 (neg2 b69)
  have b41 : v 41 := u5x3 h.g21.c3824 (neg2 b85) b36 b56 (neg2 b69)
  have b53 : v 53 := u4x1 h.g23.c4091 b46 (neg2 b63) (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4028 b43 (neg2 b63) (neg2 b70)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b75 : v 75 := u5x2 h.g35.c6605 (neg2 b53) b25 b39 (neg2 b88)
  have b89 : v 89 := u5x4 h.g43.c7771 (neg2 b53) b27 (neg2 b76) (neg2 b83)
  exact u5x5 h.g41.c7526 (neg2 b69) b40 (neg2 b75) b84 (neg2 b89)

theorem d9082 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b34)
  have b55 : ¬ v 55 := u8x0 (d9053 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : ¬ v 84 := u5x4 (d9003 v h) b55 (neg2 b4) (neg2 b32) b62
  have b69 : v 69 := u8x0 (d9071 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u5x2 h.g31.c5087 (neg2 b69) b36 b84 (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g31.c5096 (neg2 b69) b36 b84 (neg2 b85)
  have b29 : v 29 := u5x2 h.g31.c5105 (neg2 b69) b36 b84 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b29) (neg2 b4) (neg2 b32)
  have b7 : v 7 := u9x0 (d9072 v h) b1 b71 (neg2 b77) (neg2 b69) b55 b6 b62 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b83 : v 83 := u8x0 (d9077 v h) (neg2 b32) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b64 : ¬ v 64 := u5x4 h.g6.c848 (neg2 b83) b6 b55 b62
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u13x0 (d9079 v h) b43 b64 b35 b1 (neg2 b77) b55 b6 (neg2 b32) b62 (neg2 b4) b36 (neg2 b85)
  have b76 : ¬ v 76 := u13x0 (d9081 v h) (neg2 b70) b64 (neg2 b48) (neg2 b83) b35 (neg2 b69) b84 (neg2 b32) (neg2 b34) b36 (neg2 b88) (neg2 b85)
  have b63 : ¬ v 63 := u5x0 h.g30.c4931 b43 b76 b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3818 (neg2 b85) b36 b63 (neg2 b69)
  exact u4x4 h.g23.c4015 b43 (neg2 b56) b57 b64

theorem d9083 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 70 ∨ v 43 ∨ ¬ v 48 ∨ v 6 ∨ ¬ v 69 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b68 : ¬ v 68 := u4x0 h.g37.c7022 b32 b84 (neg2 b88)
  have b46 : v 46 := u5x1 h.g38.c7076 (neg2 b70) b32 b84 (neg2 b88)
  have b41 : ¬ v 41 := u4x2 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b48)
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b40 : v 40 := u4x1 h.g19.c3545 b36 b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b5 : v 5 := u5x1 h.g5.c646 (neg2 b75) (neg2 b50) b6 b68
  exact u4x4 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5) (neg2 b40)

theorem d9084 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 84 ∨ ¬ v 70 ∨ ¬ v 48 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b63 : ¬ v 63 := u4x2 h.g23.c4019 b43 (neg2 b56) (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b55 : ¬ v 55 := u5x2 h.g21.c3827 (neg2 b85) b36 b63 (neg2 b69)
  exact u4x4 h.g17.c3306 (neg2 b84) b35 b55 b62

theorem d9085 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 1 ∨ v 6 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u11x0 (d9083 v h) (neg2 b70) b43 (neg2 b48) b6 (neg2 b69) b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b56 : ¬ v 56 := u9x0 (d9084 v h) (neg2 b84) (neg2 b70) (neg2 b48) (neg2 b69) (neg2 b34) b62 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3818 (neg2 b85) b36 b56 (neg2 b69)
  have b41 : v 41 := u5x3 h.g21.c3824 (neg2 b85) b36 b56 (neg2 b69)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4028 b43 (neg2 b63) (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b89 : v 89 := u5x4 h.g43.c7690 (neg2 b50) b6 (neg2 b76) (neg2 b83)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  exact u4x4 h.g41.c7532 (neg2 b69) b40 (neg2 b75) (neg2 b89)

theorem d9086 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 6 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b70 : ¬ v 70 := u11x0 (d9085 v h) b1 b6 (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : v 5 := u5x2 h.g7.c925 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b40 : ¬ v 40 := u4x3 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b47 : v 47 := u4x3 h.g41.c7533 (neg2 b69) b40 (neg2 b75)
  have b61 : v 61 := u4x2 h.g21.c3755 (neg2 b75) b40 (neg2 b69)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  exact u5x5 h.g18.c3433 (neg2 b88) b32 b33 (neg2 b61) b70

theorem d9087 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 75 ∨ v 70 ∨ ¬ v 48 ∨ ¬ v 69 ∨ v 32 ∨ ¬ v 34 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u4x3 h.g41.c7533 (neg2 b69) b40 (neg2 b75)
  have b61 : v 61 := u4x2 h.g21.c3755 (neg2 b75) b40 (neg2 b69)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  exact u5x5 h.g18.c3433 (neg2 b88) b32 b33 (neg2 b61) b70

theorem d9088 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 70 ∨ v 6 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : v 1 := u10x0 (d9086 v h) b6 (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b40 : v 40 := u8x0 (d9087 v h) (neg2 b75) b70 (neg2 b48) (neg2 b69) b32 (neg2 b34) (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b64 : ¬ v 64 := u5x4 h.g7.c866 (neg2 b83) b6 b5 b62
  have b7 : v 7 := u4x3 h.g5.c657 (neg2 b75) b5 b6
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b63 : ¬ v 63 := u4x2 h.g23.c4018 b43 (neg2 b56) b64
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b55 : ¬ v 55 := u5x2 h.g21.c3826 (neg2 b85) b36 b63 b70
  exact u5x5 h.g17.c3305 (neg2 b84) b35 b55 b62 (neg2 b68)

theorem d9089 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 63 ∨ v 43 ∨ ¬ v 48 ∨ v 6 ∨ ¬ v 83 ∨ ¬ v 39 ∨ v 62 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b64 : ¬ v 64 := u5x4 h.g7.c866 (neg2 b83) b6 b5 b62
  exact u4x4 h.g23.c4027 b43 b47 (neg2 b63) b64

theorem d9090 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 6 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b56 : ¬ v 56 := u11x0 (d9088 v h) b70 b6 (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g18.c3412 (neg2 b88) b32 b56 b70
  have b61 : ¬ v 61 := u5x3 h.g18.c3415 (neg2 b88) b32 b56 b70
  have b41 : v 41 := u5x3 h.g21.c3824 (neg2 b85) b36 b56 (neg2 b69)
  have b40 : ¬ v 40 := u10x0 (d9089 v h) (neg2 b41) (neg2 b63) b43 (neg2 b48) b6 (neg2 b83) (neg2 b39) b62 (neg2 b4)
  have b75 : ¬ v 75 := u4x0 h.g21.c3755 b40 b61 (neg2 b69)
  have b42 : v 42 := u5x1 h.g21.c3809 (neg2 b77) b40 b61 (neg2 b69)
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  exact u5x5 h.g6.c849 (neg2 b83) b6 b55 b62 b7

theorem d9091 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : v 48 := u4x3 h.g42.c7575 b6 b71 (neg2 b83)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u10x0 (d9090 v h) b6 (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u11x0 (d9083 v h) (neg2 b70) b43 (neg2 b48) b6 (neg2 b69) b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b56 : ¬ v 56 := u9x0 (d9084 v h) (neg2 b84) (neg2 b70) (neg2 b48) (neg2 b69) (neg2 b34) b62 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3818 (neg2 b85) b36 b56 (neg2 b69)
  have b76 : v 76 := u5x2 h.g30.c4931 (neg2 b63) b43 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4028 b43 (neg2 b63) (neg2 b70)
  have b49 : v 49 := u4x1 h.g49.c8529 (neg2 b63) (neg2 b77) (neg2 b84)
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  exact u5x5 h.g17.c3323 (neg2 b84) b35 b33 b62 (neg2 b68)

theorem d9092 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b6 : v 6 := u9x0 (d9091 v h) (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  have b55 : ¬ v 55 := u4x1 h.g19.c3536 b36 b41 (neg2 b69)
  have b48 : v 48 := u5x1 h.g26.c4439 (neg2 b83) b55 b62 (neg2 b70)
  have b84 : ¬ v 84 := u9x1 (d9084 v h) (neg2 b56) (neg2 b70) (neg2 b48) (neg2 b69) (neg2 b34) b62 b36 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  exact u5x5 h.g38.c7076 (neg2 b70) b46 b32 b84 (neg2 b88)

theorem d9093 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 49 ∨ v 5 ∨ ¬ v 56 ∨ v 55 ∨ ¬ v 6 ∨ v 32 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b82 : v 82 := u5x3 h.g36.c6698 (neg2 b56) b46 b32 (neg2 b88)
  exact u5x5 h.g6.c822 (neg2 b82) b5 b55 b62 b7

theorem d9094 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b6 : v 6 := u9x0 (d9091 v h) (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b55 : ¬ v 55 := u4x1 h.g19.c3536 b36 b41 (neg2 b69)
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b40 : v 40 := u4x1 h.g19.c3545 b36 b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b70 : ¬ v 70 := u9x0 (d9092 v h) (neg2 b83) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c910 (neg2 b85) b1 (neg2 b50) b70
  have b49 : v 49 := u4x1 h.g25.c4290 (neg2 b77) (neg2 b56) (neg2 b63)
  have b48 : ¬ v 48 := u10x0 (d9093 v h) (neg2 b49) b5 (neg2 b56) b55 (neg2 b6) b32 b62 (neg2 b4) (neg2 b88)
  have b76 : ¬ v 76 := u4x2 h.g44.c7854 (neg2 b56) b48 (neg2 b83)
  have b43 : v 43 := u5x1 h.g30.c4931 (neg2 b63) b76 b36 (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b68 : ¬ v 68 := u4x0 h.g37.c7022 b32 b84 (neg2 b88)
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u5x5 h.g18.c3433 (neg2 b88) b32 b33 (neg2 b61) b70

theorem d9095 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b83 : ¬ v 83 := u8x0 (d9094 v h) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b29 : v 29 := u4x2 h.g31.c5111 (neg2 b69) b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b55 : ¬ v 55 := u4x1 h.g19.c3536 b36 b41 (neg2 b69)
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b40 : v 40 := u4x1 h.g19.c3545 b36 b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b7 : v 7 := u4x1 h.g6.c696 (neg2 b77) (neg2 b50) b61
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  exact u4x4 h.g37.c7022 (neg2 b68) b32 b84 (neg2 b88)

theorem d9096 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u8x0 (d9095 v h) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b83 : ¬ v 83 := u8x0 (d9094 v h) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b71 : ¬ v 71 := u4x2 h.g31.c5102 (neg2 b69) b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b7 : v 7 := u4x1 h.g6.c711 (neg2 b77) b5 b6
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b54 : v 54 := u5x2 h.g21.c3791 (neg2 b77) b42 b61 (neg2 b69)
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b63 : ¬ v 63 := u5x0 h.g37.c6887 b46 b32 b83 (neg2 b88)
  have b70 : v 70 := u5x4 h.g18.c3421 (neg2 b88) b32 (neg2 b54) b63
  have b56 : v 56 := u5x2 h.g21.c3818 (neg2 b85) b36 b63 (neg2 b69)
  have b48 : v 48 := u4x2 h.g23.c4103 b46 (neg2 b56) (neg2 b70)
  have b84 : ¬ v 84 := u9x1 (d9084 v h) (neg2 b56) (neg2 b70) (neg2 b48) (neg2 b69) (neg2 b34) b62 b36 (neg2 b85)
  exact u5x5 h.g38.c7076 (neg2 b70) b46 b32 b84 (neg2 b88)

theorem d9097 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b39 : v 39 := u4x1 h.g38.c7055 (neg2 b69) b32 (neg2 b88)
  have b83 : ¬ v 83 := u8x0 (d9094 v h) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g36.c6833 b32 b83 (neg2 b88)
  have b40 : ¬ v 40 := u8x0 (d9096 v h) (neg2 b69) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3836 (neg2 b85) b36 b40 (neg2 b69)
  have b42 : v 42 := u5x1 h.g21.c3809 (neg2 b77) b40 b61 (neg2 b69)
  have b49 : v 49 := u4x1 h.g49.c8526 (neg2 b63) (neg2 b77) b83
  have b46 : v 46 := u5x1 h.g37.c6887 (neg2 b63) b32 b83 (neg2 b88)
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d9098 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 39 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b42 : v 42 := u4x1 h.g21.c3810 (neg2 b77) b40 b61
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b29 : v 29 := u4x1 h.g28.c4706 (neg2 b54) b36 (neg2 b85)
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b47 : v 47 := u4x1 h.g26.c4429 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  have b1 : ¬ v 1 := u4x0 h.g0.c67 (neg2 b29) (neg2 b5) (neg2 b33)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b67 : v 67 := u4x3 h.g23.c4102 b46 (neg2 b56) b48
  exact u4x4 h.g12.c2393 b22 b50 b27 (neg2 b67)

theorem d9099 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 ∨ ¬ v 42 ∨ ¬ v 61 ∨ v 40 ∨ ¬ v 77 ∨ v 69 ∨ v 32 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b68 : ¬ v 68 := u5x4 h.g18.c3425 (neg2 b88) b32 (neg2 b54) (neg2 b61)
  have b35 : v 35 := u5x4 h.g18.c3426 (neg2 b88) b32 (neg2 b54) (neg2 b61)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b41 : v 41 := u5x3 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b68
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d9100 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 46 ∨ ¬ v 39 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u10x0 (d9098 v h) (neg2 b39) b40 (neg2 b77) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g29.c4895 (neg2 b61) b36 (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b6 : v 6 := u12x0 (d9099 v h) b7 (neg2 b42) (neg2 b61) b40 (neg2 b77) b69 b32 (neg2 b34) b36 (neg2 b88) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b70 : v 70 := u5x4 h.g22.c3841 (neg2 b85) b36 b40 b41
  have b71 : ¬ v 71 := u5x2 h.g30.c4967 (neg2 b64) b1 b36 (neg2 b85)
  have b84 : v 84 := u5x3 h.g38.c7076 (neg2 b70) b46 b32 (neg2 b88)
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b5 : v 5 := u5x2 h.g7.c892 (neg2 b84) b7 b62 b69
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u4x4 h.g41.c7513 (neg2 b68) b33 b40 b91

theorem d9101 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 83 ∨ ¬ v 61 ∨ ¬ v 39 ∨ v 40 ∨ ¬ v 77 ∨ v 69 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b63 : v 63 := u5x3 h.g21.c3837 (neg2 b85) b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b49 : v 49 := u4x1 h.g49.c8532 (neg2 b63) (neg2 b77) b42
  have b55 : v 55 := u5x2 h.g6.c850 (neg2 b83) b6 (neg2 b57) b69
  have b71 : ¬ v 71 := u5x2 (d8595 v h) b36 b6 (neg2 b83) (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b35 : v 35 := u5x1 (d9045 v h) b42 b90 (neg2 b77) (neg2 b55)
  have b33 : v 33 := u5x1 h.g40.c7315 (neg2 b61) (neg2 b75) b40 b90
  have b47 : v 47 := u4x1 h.g40.c7371 (neg2 b63) (neg2 b75) b40
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d9102 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b61 : v 61 := u10x0 (d9098 v h) (neg2 b39) b40 (neg2 b77) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b42 : v 42 := u10x0 (d9101 v h) (neg2 b83) (neg2 b61) (neg2 b39) b40 (neg2 b77) b69 (neg2 b4) b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b46 : v 46 := u11x1 (d9100 v h) (neg2 b42) (neg2 b39) b40 (neg2 b77) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : v 6 := u12x0 (d9099 v h) b7 (neg2 b42) (neg2 b61) b40 (neg2 b77) b69 b32 (neg2 b34) b36 (neg2 b88) (neg2 b85)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b56 : ¬ v 56 := u5x2 h.g26.c4447 (neg2 b83) b48 b62 b69
  have b55 : v 55 := u5x2 h.g26.c4438 (neg2 b83) b48 b62 b69
  have b75 : v 75 := u5x2 h.g44.c7818 (neg2 b55) b41 (neg2 b83) b48
  have b68 : ¬ v 68 := u5x4 h.g18.c3416 (neg2 b88) b32 b56 (neg2 b61)
  exact u5x5 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41 b68

theorem d9103 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 77 ∨ v 32 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u4x0 h.g37.c6839 b32 b39 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6650 b32 b39 (neg2 b88)
  have b11 : v 11 := u4x0 h.g35.c6488 b32 b39 (neg2 b88)
  have b7 : v 7 := u4x1 h.g5.c687 (neg2 b77) b54 b61
  have b14 : v 14 := u4x1 h.g9.c1335 (neg2 b77) b54 b61
  exact u4x4 h.g0.c18 (neg2 b4) (neg2 b11) (neg2 b7) (neg2 b14)

theorem d9104 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 54 ∨ v 5 ∨ ¬ v 39 ∨ ¬ v 77 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x1 h.g6.c705 (neg2 b77) b5 b61
  have b42 : v 42 := u4x1 h.g21.c3792 (neg2 b77) b54 b61
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d9105 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u5x0 (d9103 v h) (neg2 b77) b32 (neg2 b4) (neg2 b88)
  have b40 : v 40 := u9x1 (d9102 v h) (neg2 b39) (neg2 b77) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b54 : ¬ v 54 := u4x0 h.g35.c6644 b32 b82 (neg2 b88)
  have b61 : v 61 := u6x0 (d9104 v h) b54 b5 (neg2 b39) (neg2 b77) (neg2 b4)
  have b29 : v 29 := u4x1 h.g29.c4895 (neg2 b61) b36 (neg2 b85)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b6 : v 6 := u5x1 h.g7.c865 (neg2 b83) b5 b62 b69
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b42 : v 42 := u4x1 h.g21.c3798 (neg2 b77) b54 b41
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  have b68 : ¬ v 68 := u4x0 h.g37.c7022 b32 b84 (neg2 b88)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  exact u4x4 h.g38.c7086 b5 b71 b78 b47

theorem d9106 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 5 ∨ ¬ v 39 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g29.c4895 (neg2 b61) b36 (neg2 b85)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b6 : v 6 := u5x1 h.g7.c865 (neg2 b83) b5 b62 b69
  have b1 : ¬ v 1 := u4x0 h.g0.c68 (neg2 b29) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b71 : ¬ v 71 := u5x2 h.g27.c4583 (neg2 b50) b1 b82 (neg2 b85)
  have b27 : v 27 := u5x1 h.g14.c2791 (neg2 b83) b55 b62 b69
  have b48 : v 48 := u4x1 h.g26.c4444 (neg2 b83) b55 b69
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b67 : ¬ v 67 := u5x0 h.g30.c5039 b22 b77 b36 (neg2 b85)
  have b60 : ¬ v 60 := u4x2 h.g12.c2407 b22 b26 b64
  exact u4x4 h.g16.c3133 b32 b33 b60 b67

theorem d9107 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 41 ∨ v 5 ∨ ¬ v 39 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b56 : ¬ v 56 := u5x0 h.g36.c6698 b46 b32 b82 (neg2 b88)
  have b70 : v 70 := u5x4 h.g21.c3823 (neg2 b85) b36 b56 b41
  have b42 : v 42 := u5x4 h.g21.c3825 (neg2 b85) b36 b56 b41
  have b84 : v 84 := u5x3 h.g38.c7058 (neg2 b70) b46 b77 (neg2 b88)
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  exact u5x5 h.g7.c892 (neg2 b84) b7 b5 b62 b69

theorem d9108 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : ¬ v 61 := u9x0 (d9106 v h) b5 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b46 : v 46 := u10x0 (d9107 v h) b41 b5 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b48 : ¬ v 48 := u4x3 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b49 : v 49 := u5x4 h.g24.c4233 (neg2 b75) b47 (neg2 b56) b61
  have b7 : v 7 := u4x3 h.g5.c651 (neg2 b75) b5 b61
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d9109 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 47 ∨ ¬ v 46 ∨ v 41 ∨ v 61 ∨ v 82 ∨ ¬ v 39 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b56 : v 56 := u5x2 h.g21.c3825 (neg2 b85) b36 b41 b42
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  exact u4x4 h.g24.c4242 (neg2 b75) b47 b61 b49

theorem d9110 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u9x0 (d9108 v h) (neg2 b39) (neg2 b40) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b61 : ¬ v 61 := u9x0 (d9106 v h) b5 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b54 : ¬ v 54 := u4x0 h.g35.c6644 b32 b82 (neg2 b88)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b46 : v 46 := u10x0 (d9107 v h) b41 b5 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b47 : ¬ v 47 := u4x3 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40)
  have b7 : ¬ v 7 := u10x0 (d9109 v h) b47 (neg2 b46) b41 b61 b82 (neg2 b39) (neg2 b4) b36 (neg2 b85)
  have b75 : ¬ v 75 := u5x0 h.g5.c639 b5 b54 b6 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b89 : ¬ v 89 := u4x0 h.g8.c1035 b5 b6 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1089 b7 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b64 : ¬ v 64 := u5x0 h.g44.c7867 b6 b77 b84 b91
  exact u4x4 h.g19.c3526 b36 b50 b41 b64

theorem d9111 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 41 ∨ v 83 ∨ v 61 ∨ v 5 ∨ ¬ v 39 ∨ ¬ v 40 ∨ v 77 ∨ v 69 ∨ v 32 ∨ ¬ v 34 ∨ v 62 ∨ v 81 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b54 : ¬ v 54 := u4x0 h.g35.c6644 b32 b82 (neg2 b88)
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b70 : v 70 := u5x4 h.g18.c3430 (neg2 b88) b32 b33 b63
  have b68 : ¬ v 68 := u5x4 h.g18.c3431 (neg2 b88) b32 b33 b63
  have b29 : v 29 := u5x1 h.g16.c3160 (neg2 b78) b33 b62 b69
  have b43 : v 43 := u5x1 h.g31.c5117 (neg2 b70) b77 (neg2 b78) (neg2 b85)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b39) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b74 : ¬ v 74 := u5x0 h.g13.c2548 b25 b54 b61 b68
  have b48 : ¬ v 48 := u4x3 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34)
  exact u4x4 h.g42.c7653 b27 b74 b81 b48

theorem d9112 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b5 : ¬ v 5 := u4x2 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b61 : ¬ v 61 := u9x0 (d9106 v h) b5 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b6 : ¬ v 6 := u9x0 (d9108 v h) (neg2 b39) (neg2 b40) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b41 : v 41 := u9x0 (d9110 v h) (neg2 b39) (neg2 b40) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b47 : v 47 := u15x0 (d9111 v h) (neg2 b41) b83 b61 b5 (neg2 b39) (neg2 b40) b77 b69 b32 (neg2 b34) b62 b81 (neg2 b88) (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b56 : ¬ v 56 := u5x0 h.g36.c6698 b46 b32 b82 (neg2 b88)
  have b63 : ¬ v 63 := u5x0 h.g37.c6887 b46 b32 b83 (neg2 b88)
  have b42 : v 42 := u5x4 h.g21.c3819 (neg2 b85) b36 b56 b63
  have b35 : v 35 := u5x4 h.g18.c3414 (neg2 b88) b32 b56 b63
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d9113 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 77 ∨ v 32 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u4x0 h.g35.c6515 b32 b39 (neg2 b88)
  have b61 : ¬ v 61 := u4x0 h.g37.c6839 b32 b39 (neg2 b88)
  have b54 : ¬ v 54 := u4x0 h.g36.c6650 b32 b39 (neg2 b88)
  have b68 : ¬ v 68 := u5x0 h.g37.c7010 b32 b77 b39 (neg2 b88)
  have b11 : v 11 := u4x0 h.g35.c6488 b32 b39 (neg2 b88)
  have b73 : ¬ v 73 := u6x0 (d8952 v h) (neg2 b18) (neg2 b4) b61 b68 (neg2 b11)
  have b72 : ¬ v 72 := u6x4 (d8810 v h) b54 b61 (neg2 b11) (neg2 b18) b68
  have b15 : v 15 := u4x0 h.g27.c4526 b73 b36 (neg2 b85)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  exact u4x4 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b11) (neg2 b18)

theorem d9114 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 68 ∨ v 54 ∨ v 40 ∨ ¬ v 39 ∨ v 77 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d9115 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 68 ∨ v 54 ∨ v 61 ∨ v 40 ∨ ¬ v 39 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g20.c3673 (neg2 b72) b40 b61 b68
  have b2 : v 2 := u5x1 h.g5.c550 (neg2 b72) b54 b61 b68
  exact u4x4 h.g0.c92 (neg2 b2) (neg2 b37) (neg2 b4) (neg2 b39)

theorem d9116 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 54 ∨ v 61 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u8x1 (d9112 v h) (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b1 : v 1 := u9x0 (d9114 v h) b68 b54 b40 (neg2 b39) b77 (neg2 b4) b36 (neg2 b85)
  have b72 : ¬ v 72 := u7x0 (d9115 v h) b68 b54 b61 b40 (neg2 b39) (neg2 b4)
  have b8 : v 8 := u4x0 h.g27.c4499 b72 b36 (neg2 b85)
  have b11 : ¬ v 11 := u4x3 h.g0.c3 (neg2 b1) (neg2 b8) (neg2 b4)
  have b79 : v 79 := u4x2 h.g35.c6482 b11 b32 (neg2 b88)
  have b74 : ¬ v 74 := u5x0 h.g9.c1252 b11 b54 b61 b68
  have b9 : v 9 := u5x1 h.g9.c1387 (neg2 b79) b55 b62 b69
  have b23 : v 23 := u5x1 h.g13.c2683 (neg2 b79) b55 b62 b69
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  exact u4x4 h.g1.c148 (neg2 b8) (neg2 b22) (neg2 b9) (neg2 b23)

theorem d9117 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 1 ∨ v 11 ∨ ¬ v 8 ∨ ¬ v 29 ∨ v 77 ∨ ¬ v 34 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x2 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b34)
  have b81 : ¬ v 81 := u4x0 (d9038 v h) b36 (neg2 b85) (neg2 b88)
  have b22 : v 22 := u4x0 h.g27.c4547 b74 b81 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b25 : ¬ v 25 := u4x3 h.g0.c45 (neg2 b1) (neg2 b22) (neg2 b4)
  have b48 : v 48 := u4x3 h.g42.c7653 b27 b74 b81
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b12 : v 12 := u5x2 h.g10.c1654 (neg2 b88) b11 b13 b70
  have b26 : v 26 := u5x2 h.g14.c2950 (neg2 b88) b25 b27 b70
  exact u4x4 h.g1.c151 (neg2 b8) (neg2 b22) (neg2 b12) (neg2 b26)

theorem d9118 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 11 ∨ ¬ v 8 ∨ v 54 ∨ v 61 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : v 68 := u9x0 (d9116 v h) b54 b61 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g31.c5084 (neg2 b68) b36 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b74 : v 74 := u11x0 (d9117 v h) (neg2 b1) b11 (neg2 b8) (neg2 b29) b77 (neg2 b34) (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b14 : v 14 := u5x4 h.g9.c1254 (neg2 b74) b11 b54 b61
  have b35 : ¬ v 35 := u4x3 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14)
  have b7 : ¬ v 7 := u4x2 h.g0.c6 (neg2 b1) (neg2 b8) (neg2 b14)
  have b33 : v 33 := u5x2 h.g17.c3323 (neg2 b84) b35 b62 (neg2 b68)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  exact u4x4 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5) (neg2 b33)

theorem d9119 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 13 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 84 ∨ v 54 ∨ v 61 ∨ v 40 ∨ ¬ v 39 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b7 : v 7 := u4x3 h.g5.c666 (neg2 b76) b6 b54
  have b14 : v 14 := u4x3 h.g9.c1314 (neg2 b76) b13 b54
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14)
  have b75 : ¬ v 75 := u5x0 h.g20.c3738 b40 b54 b61 b42
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  exact u4x4 h.g28.c4715 (neg2 b55) b36 b75 (neg2 b85)

theorem d9120 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 54 ∨ v 61 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u9x0 (d9116 v h) b54 b61 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g31.c5084 (neg2 b68) b36 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u8x1 (d9112 v h) (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b13 : ¬ v 13 := u4x2 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b34)
  have b1 : v 1 := u14x0 (d9119 v h) b13 (neg2 b8) (neg2 b29) (neg2 b84) b54 b61 b40 (neg2 b39) b77 b62 (neg2 b4) b36 (neg2 b85)
  have b11 : ¬ v 11 := u4x3 h.g0.c3 (neg2 b1) (neg2 b8) (neg2 b4)
  exact u11x11 (d9118 v h) (neg2 b1) b11 (neg2 b8) b54 b61 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)

theorem d9121 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ ¬ v 1 ∨ ¬ v 84 ∨ ¬ v 68 ∨ v 61 ∨ v 40 ∨ ¬ v 39 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u4x1 h.g31.c5084 (neg2 b68) b36 (neg2 b85)
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b33 : v 33 := u5x2 h.g17.c3323 (neg2 b84) b35 b62 (neg2 b68)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b42 : v 42 := u4x3 h.g21.c3756 (neg2 b75) b40 b61
  have b7 : v 7 := u4x3 h.g5.c657 (neg2 b75) b5 b6
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d9122 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 71 ∨ ¬ v 84 ∨ ¬ v 68 ∨ v 61 ∨ v 40 ∨ ¬ v 39 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u4x1 h.g31.c5084 (neg2 b68) b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u12x0 (d9121 v h) b6 (neg2 b1) (neg2 b84) (neg2 b68) b61 b40 (neg2 b39) b62 (neg2 b4) b36 (neg2 b85)
  have b7 : ¬ v 7 := u4x2 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  exact u4x4 h.g41.c7513 (neg2 b68) b33 b40 b91

theorem d9123 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 61 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u8x1 (d9112 v h) (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : v 68 := u9x0 (d9116 v h) b54 b61 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b8 : ¬ v 8 := u9x0 (d9120 v h) b54 b61 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b72 : v 72 := u4x1 h.g27.c4499 b8 b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x1 h.g27.c4508 b8 b36 (neg2 b85)
  have b1 : ¬ v 1 := u12x0 (d9122 v h) b71 (neg2 b84) (neg2 b68) b61 b40 (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b7 : v 7 := u4x3 h.g5.c666 (neg2 b76) b6 b54
  have b42 : ¬ v 42 := u4x3 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7)
  have b75 : ¬ v 75 := u5x0 h.g20.c3738 b40 b54 b61 b42
  have b37 : v 37 := u5x1 h.g20.c3675 (neg2 b72) b40 b61 b42
  have b50 : ¬ v 50 := u5x0 h.g27.c4580 b1 b75 b36 (neg2 b85)
  have b51 : ¬ v 51 := u5x0 h.g28.c4607 b8 b75 b36 (neg2 b85)
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b58 : ¬ v 58 := u4x2 h.g8.c1093 b8 b50 b64
  exact u4x4 h.g15.c3062 b30 b51 b58 (neg2 b68)

theorem d9124 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 77 ∨ v 69 ∨ v 32 ∨ ¬ v 34 ∨ v 62 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x1 h.g28.c4706 (neg2 b54) b36 (neg2 b85)
  have b82 : v 82 := u4x2 h.g35.c6644 (neg2 b54) b32 (neg2 b88)
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  have b47 : v 47 := u4x1 h.g26.c4429 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b1 : ¬ v 1 := u4x0 h.g0.c67 (neg2 b29) (neg2 b5) (neg2 b33)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b64 : ¬ v 64 := u5x0 h.g30.c4959 b1 b77 b36 b43
  have b70 : ¬ v 70 := u5x0 h.g31.c5120 b43 b77 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g11.c2203 (neg2 b85) b15 b20 b70
  exact u4x4 h.g23.c4021 b43 (neg2 b56) b48 b64

theorem d9125 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 61 ∨ v 69 ∨ v 32 ∨ v 62 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b84 : v 84 := u4x2 h.g37.c7022 (neg2 b68) b32 (neg2 b88)
  have b56 : v 56 := u5x2 h.g18.c3416 (neg2 b88) b32 (neg2 b61) (neg2 b68)
  have b53 : v 53 := u4x1 h.g16.c3119 b32 (neg2 b61) (neg2 b68)
  have b48 : v 48 := u5x1 h.g26.c4447 (neg2 b83) (neg2 b56) b62 b69
  have b49 : v 49 := u4x1 h.g26.c4476 (neg2 b84) (neg2 b56) b62
  have b28 : v 28 := u5x1 h.g14.c2827 (neg2 b84) (neg2 b53) b62 b69
  have b27 : v 27 := u5x1 h.g14.c2800 (neg2 b83) (neg2 b53) b62 b69
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d9126 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ ¬ v 85 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u7x0 (d9082 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b69 : ¬ v 69 := u7x0 (d9097 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b77 : ¬ v 77 := u7x0 (d9105 v h) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b40 : ¬ v 40 := u8x1 (d9112 v h) (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b54 : ¬ v 54 := u9x0 (d9124 v h) b77 b69 b32 (neg2 b34) b62 b36 (neg2 b88) (neg2 b85)
  have b61 : v 61 := u8x1 (d9123 v h) b54 (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b29 : v 29 := u4x1 h.g29.c4895 (neg2 b61) b36 (neg2 b85)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b5 : v 5 := u9x1 (d9106 v h) (neg2 b61) (neg2 b39) (neg2 b34) b62 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b68 : ¬ v 68 := u6x0 (d9125 v h) (neg2 b61) b69 b32 b62 (neg2 b88)
  have b1 : v 1 := u9x0 (d9114 v h) b68 b54 b40 (neg2 b39) b77 (neg2 b4) b36 (neg2 b85)
  have b6 : ¬ v 6 := u4x2 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b71 : ¬ v 71 := u5x2 (d8595 v h) b36 b6 (neg2 b83) (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  exact u4x4 h.g40.c7324 (neg2 b61) b33 b40 b90

theorem d9127 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 54 ∨ ¬ v 1 ∨ v 77 ∨ v 62 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 88 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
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
  have b29 : v 29 := u4x1 h.g29.c4895 (neg2 b61) b36 (neg2 b85)
  have b32 : ¬ v 32 := u4x3 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b4)
  have b39 : v 39 := u7x0 (d9113 v h) b77 b32 (neg2 b4) b36 (neg2 b88) (neg2 b85)
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b68 : ¬ v 68 := u6x0 (d9125 v h) (neg2 b61) b69 b32 b62 (neg2 b88)
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b33 : v 33 := u4x2 h.g17.c3301 (neg2 b83) b34 b69
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b57 : ¬ v 57 := u5x3 h.g5.c634 (neg2 b75) b5 b54 b68
  have b41 : ¬ v 41 := u4x3 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6)
  have b89 : v 89 := u5x4 h.g44.c7831 (neg2 b55) b41 b34 b82
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b7 : ¬ v 7 := u4x2 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b42)
  have b84 : v 84 := u5x3 h.g40.c7382 (neg2 b64) b5 b77 (neg2 b89)
  exact u5x5 h.g7.c893 (neg2 b84) b7 b5 b62 (neg2 b64)

theorem d9128 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 68 ∨ v 61 ∨ ¬ v 1 ∨ v 69 ∨ v 34 ∨ v 36 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b33 : v 33 := u4x2 h.g17.c3301 (neg2 b83) b34 b69
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  exact u4x4 h.g5.c649 (neg2 b75) b5 b61 b68

end Cached8101.SevenCore
