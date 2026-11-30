import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup16

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13731 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  have b83 : ¬ v 83 := u6x0 (d13730 v h) (neg2 b91) b42 b43 b6 b47
  have b29 : v 29 := u4x2 (d11543 v h) b83 (neg2 b57) b43
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : v 75 := u4x2 h.g28.c4737 (neg2 b56) b43 b82
  exact u4x4 h.g24.c4241 (neg2 b75) b47 b61 (neg2 b70)

theorem d13733 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 90 ∨ ¬ v 62 ∨ ¬ v 5 ∨ v 83 ∨ ¬ v 35 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  exact u5x5 h.g37.c6859 (neg2 b62) b39 b32 b83 b90

theorem d13734 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 62 ∨ v 83 ∨ ¬ v 40 ∨ ¬ v 29 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b5 : v 5 := u5x1 h.g39.c7212 (neg2 b57) b33 b83 b47
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b91 : ¬ v 91 := u5x0 (d13731 v h) b42 b43 b6 b47
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b4 : ¬ v 4 := u7x0 (d13733 v h) b90 (neg2 b62) (neg2 b5) b83 (neg2 b35) (neg2 b40)
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b32 : v 32 := u5x2 h.g36.c6724 (neg2 b57) b4 b83 b90
  have b49 : ¬ v 49 := u4x3 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35)
  have b81 : v 81 := u6x2 (d9854 v h) b74 (neg2 b5) b47 b49 (neg2 b7)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b55 : ¬ v 55 := u5x0 h.g47.c8301 b42 b75 b82 b49
  have b69 : v 69 := u11x2 (d10923 v h) b4 b47 b83 b55 b90 (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  exact u5x5 h.g38.c7033 (neg2 b69) b39 b77 (neg2 b81) b91

theorem d13735 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 56 ∨ v 82 ∨ v 34 ∨ ¬ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u4x3 h.g18.c3473 (neg2 b90) b34 b56
  have b54 : ¬ v 54 := u5x0 h.g43.c7796 b34 (neg2 b76) b82 (neg2 b90)
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d13736 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 62 ∨ v 56 ∨ v 50 ∨ ¬ v 5 ∨ ¬ v 84 ∨ v 82 ∨ ¬ v 40 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b55 : v 55 := u7x4 (d13723 v h) b62 (neg2 b84) (neg2 b5) b68 (neg2 b76) b47
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b41 : v 41 := u4x1 h.g21.c3780 (neg2 b76) (neg2 b55) b42
  have b26 : ¬ v 26 := u5x0 (d13421 v h) b64 (neg2 b41) b50 (neg2 b40)
  have b27 : v 27 := u4x1 h.g13.c2626 (neg2 b76) b26 b68
  have b28 : v 28 := u5x4 h.g14.c2955 (neg2 b89) b26 b56 b63
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d13737 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 40 ∨ ¬ v 29 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b5 : v 5 := u5x1 h.g39.c7212 (neg2 b57) b33 b83 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  have b56 : ¬ v 56 := u4x0 h.g28.c4737 b43 b75 b82
  have b90 : ¬ v 90 := u6x0 (d13735 v h) b56 b82 b34 (neg2 b76) b6
  have b62 : ¬ v 62 := u9x1 (d13734 v h) b90 b83 (neg2 b40) (neg2 b29) b42 b43 b6 b47
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b68 : v 68 := u12x0 (d13736 v h) b62 b56 b50 (neg2 b5) (neg2 b84) b82 (neg2 b40) b42 b43 b6 b47
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d13738 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 29 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u5x0 (d13731 v h) b42 b43 b6 b47
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b83 : v 83 := u7x0 (d13737 v h) (neg2 b40) (neg2 b29) b42 b43 b6 b47
  have b68 : ¬ v 68 := u5x0 h.g45.c7987 b34 (neg2 b76) (neg2 b83) b91
  have b90 : ¬ v 90 := u4x3 h.g42.c7583 b6 (neg2 b76) (neg2 b83)
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b41 : v 41 := u5x1 h.g45.c8023 (neg2 b69) b34 (neg2 b83) b91
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b26 : ¬ v 26 := u5x0 (d13421 v h) b64 (neg2 b41) b50 (neg2 b40)
  have b27 : v 27 := u4x1 h.g13.c2626 (neg2 b76) b26 b68
  have b67 : ¬ v 67 := u4x3 h.g14.c2972 (neg2 b89) b26 b63
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b32 : v 32 := u4x0 h.g16.c3139 b33 b34 b67
  have b49 : ¬ v 49 := u4x3 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b77 : v 77 := u4x2 h.g38.c7036 (neg2 b69) b39 b91
  exact u4x4 h.g48.c8503 (neg2 b62) b42 (neg2 b77) b90

theorem d13739 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b91 : ¬ v 91 := u5x0 (d13731 v h) b42 b43 b6 b47
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b40 : ¬ v 40 := u6x0 (d13738 v h) (neg2 b29) b42 b43 b6 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b55 : ¬ v 55 := u5x3 (d12766 v h) b47 b40 (neg2 b70) b42
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b41 : v 41 := u4x1 h.g21.c3789 (neg2 b76) b40 b42
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7580 b6 (neg2 b76) b78
  have b54 : ¬ v 54 := u5x0 h.g43.c7795 b34 (neg2 b76) b82 b89
  have b35 : v 35 := u4x1 h.g48.c8485 (neg2 b61) b42 b90
  have b68 : v 68 := u5x4 h.g5.c661 (neg2 b76) b6 b54 (neg2 b57)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u5x3 h.g45.c7987 (neg2 b68) b34 (neg2 b76) b91
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  exact u4x4 (d11632 v h) b83 (neg2 b57) (neg2 b71) b43

theorem d13740 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b29 : ¬ v 29 := u5x0 (d13739 v h) b42 b43 b6 b47
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b50 : ¬ v 50 := u5x0 h.g43.c7681 b6 b75 (neg2 b83) b89
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d13741 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b91 : ¬ v 91 := u5x0 (d13731 v h) b42 b43 b6 b47
  have b29 : ¬ v 29 := u5x0 (d13739 v h) b42 b43 b6 b47
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b40 : v 40 := u5x0 (d13740 v h) b42 b43 b6 b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b68 : ¬ v 68 := u5x0 h.g45.c7987 b34 (neg2 b76) (neg2 b83) b91
  exact u5x5 h.g5.c670 (neg2 b76) b6 (neg2 b50) (neg2 b57) b68

theorem d13742 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 83 ∨ ¬ v 40 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b68 : v 68 := u5x1 (d13718 v h) b5 b78 (neg2 b57) b47
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  have b91 : v 91 := u4x3 h.g45.c7996 (neg2 b68) b34 (neg2 b83)
  exact u4x4 h.g48.c8483 (neg2 b61) b35 (neg2 b84) (neg2 b91)

theorem d13743 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 40 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u7x0 (d13742 v h) (neg2 b83) (neg2 b40) (neg2 b42) b64 b43 b47
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  exact u4x4 h.g17.c3303 (neg2 b83) b34 b33 b35

theorem d13744 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b83 : ¬ v 83 := u6x0 (d13743 v h) (neg2 b40) (neg2 b42) b64 b43 b47
  have b29 : v 29 := u4x2 (d11543 v h) b83 (neg2 b57) b43
  have b33 : v 33 := u5x2 h.g39.c7212 (neg2 b57) b5 b83 b47
  exact u3x3 (d13237 v h) (neg2 b33) (neg2 b40) (neg2 b29)

theorem d13745 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 34 ∨ ¬ v 5 ∨ v 35 ∨ v 71 ∨ ¬ v 76 ∨ v 83 ∨ v 75 ∨ ¬ v 77 ∨ ¬ v 33 ∨ ¬ v 42 ∨ v 63 ∨ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g19.c3504 (neg2 b91) b35 b63
  have b61 : ¬ v 61 := u4x0 h.g48.c8480 b35 b83 (neg2 b91)
  have b49 : v 49 := u4x1 h.g25.c4287 (neg2 b77) (neg2 b56) b61
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b78 : ¬ v 78 := u4x3 h.g28.c4740 (neg2 b56) b43 b75
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  exact u4x4 h.g43.c7666 b27 (neg2 b76) b41 b88

theorem d13746 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 91 ∨ v 34 ∨ v 35 ∨ ¬ v 76 ∨ ¬ v 77 ∨ ¬ v 42 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u5x3 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b91
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u5x5 (d10313 v h) (neg2 b84) b49 (neg2 b77) b35 (neg2 b70)

theorem d13747 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 83 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b29 : v 29 := u4x2 (d11543 v h) b83 (neg2 b57) b43
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b76 : v 76 := u4x1 (d11639 v h) (neg2 b57) b83 b43
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b91 : ¬ v 91 := u14x0 (d13745 v h) b34 (neg2 b5) b35 b71 (neg2 b76) b83 b75 (neg2 b77) (neg2 b33) (neg2 b42) b63 b43 (neg2 b48)
  have b68 : ¬ v 68 := u8x0 (d13746 v h) b91 b34 b35 (neg2 b76) (neg2 b77) (neg2 b42) (neg2 b48)
  have b41 : v 41 := u4x1 h.g21.c3787 (neg2 b76) b40 b68
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b90 : ¬ v 90 := u5x0 h.g18.c3477 b34 (neg2 b54) b63 b35
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  exact u5x5 (d13153 v h) b47 b61 b49 b40 (neg2 b70)

theorem d13748 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d13749 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : v 76 := u4x1 (d11639 v h) (neg2 b57) b83 b43
  have b29 : v 29 := u4x2 (d11543 v h) b83 (neg2 b57) b43
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b34 : v 34 := u5x0 (d13747 v h) b83 b43 b6 b47
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b49 : v 49 := u5x2 (d13153 v h) b47 b61 b40 (neg2 b70)
  have b31 : ¬ v 31 := u7x0 (d13748 v h) (neg2 b34) (neg2 b5) b71 (neg2 b29) (neg2 b33) (neg2 b48)
  have b3 : v 3 := u5x1 h.g33.c6076 (neg2 b57) b31 b83 b90
  have b38 : ¬ v 38 := u4x1 h.g0.c99 (neg2 b3) (neg2 b7) (neg2 b42)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  exact u4x4 h.g34.c6381 (neg2 b68) b31 b38 b45

theorem d13750 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 31 ∨ ¬ v 68 ∨ v 90 ∨ v 40 ∨ ¬ v 57 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : v 45 := u4x3 h.g34.c6381 (neg2 b68) b31 b38
  have b61 : ¬ v 61 := u4x0 h.g34.c6190 b31 b38 b90
  have b3 : v 3 := u5x1 h.g34.c6082 (neg2 b57) b31 b38 b90
  have b49 : v 49 := u5x2 (d13153 v h) b47 b61 b40 (neg2 b70)
  exact u4x4 h.g1.c120 (neg2 b3) (neg2 b45) (neg2 b7) (neg2 b49)

theorem d13751 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 69 ∨ v 50 ∨ ¬ v 82 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u4x1 h.g14.c2788 (neg2 b82) b27 b69
  have b22 : v 22 := u4x0 h.g12.c2392 b50 b27 b64
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d13752 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 80 ∨ v 3 ∨ v 31 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 85 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b21 : v 21 := u4x0 h.g46.c8130 b35 b80 b49
  have b91 : v 91 := u4x3 h.g34.c6373 (neg2 b68) b31 b84
  have b52 : v 52 := u4x1 h.g15.c3093 b31 (neg2 b61) b35
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b56 : v 56 := u5x2 h.g18.c3494 (neg2 b91) b35 b63 (neg2 b68)
  have b20 : v 20 := u4x2 h.g10.c1753 b15 (neg2 b52) b64
  have b82 : v 82 := u5x3 h.g28.c4629 (neg2 b52) b15 b75 b43
  have b66 : ¬ v 66 := u5x4 h.g11.c2207 (neg2 b85) b15 (neg2 b52) b63
  have b62 : v 62 := u5x3 h.g26.c4422 (neg2 b82) b47 (neg2 b56) b49
  have b50 : ¬ v 50 := u4x1 h.g4.c481 b3 (neg2 b57) b66
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b69 : ¬ v 69 := u5x4 h.g21.c3785 (neg2 b76) b41 b40 (neg2 b62)
  have b27 : v 27 := u7x0 (d13751 v h) b69 b50 (neg2 b82) (neg2 b29) (neg2 b33) b64
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21)
  exact u5x5 h.g14.c2865 (neg2 b85) b22 b26 b63 b28

theorem d13753 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 85 ∨ v 90 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 5 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b31 : ¬ v 31 := u7x0 (d13748 v h) (neg2 b34) (neg2 b5) b71 (neg2 b29) (neg2 b33) (neg2 b48)
  have b38 : v 38 := u7x0 (d13750 v h) b31 (neg2 b68) b90 b40 (neg2 b57) b47
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b80 : ¬ v 80 := u5x3 h.g34.c6079 (neg2 b57) b3 b31 b90
  have b49 : v 49 := u13x0 (d13752 v h) b80 b3 b31 (neg2 b29) (neg2 b68) (neg2 b85) (neg2 b34) b35 (neg2 b42) b64 b43 b47
  have b45 : ¬ v 45 := u4x1 h.g4.c435 (neg2 b38) (neg2 b42) (neg2 b49)
  have b84 : v 84 := u4x3 h.g34.c6429 (neg2 b70) b45 b31
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b78 : v 78 := u4x2 h.g33.c5790 b3 b71 b45
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b21 : v 21 := u5x1 h.g48.c8419 (neg2 b59) (neg2 b77) (neg2 b84) b90
  have b50 : ¬ v 50 := u6x0 (d10873 v h) (neg2 b57) b61 (neg2 b78) b40 b43
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  exact u4x4 h.g10.c1741 b15 b50 (neg2 b59) b64

theorem d13754 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 85 ∨ v 90 ∨ ¬ v 5 ∨ ¬ v 42 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b54 : ¬ v 54 := u6x0 (d11335 v h) b29 b47 (neg2 b85) b35 (neg2 b70)
  have b49 : v 49 := u6x2 (d11351 v h) b29 b43 (neg2 b85) b35 (neg2 b70)
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b14 : v 14 := u4x1 h.g9.c1335 (neg2 b77) b54 b61
  have b13 : ¬ v 13 := u4x0 h.g2.c231 (neg2 b48) (neg2 b14) (neg2 b49)
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  exact u4x4 h.g8.c1114 b8 b12 b13 b64

theorem d13755 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 61 ∨ v 69 ∨ ¬ v 49 ∨ v 62 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 83 ∨ ¬ v 77 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b54 : ¬ v 54 := u5x2 h.g17.c3313 (neg2 b84) b35 b62 b69
  have b26 : v 26 := u7x0 (d11337 v h) b69 b62 (neg2 b83) (neg2 b84) (neg2 b49) (neg2 b48)
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d13756 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 49 ∨ v 31 ∨ v 90 ∨ ¬ v 42 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u5x5 h.g34.c6082 (neg2 b57) b3 b31 b38 b90

theorem d13757 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 62 ∨ v 78 ∨ v 31 ∨ v 41 ∨ v 90 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 83 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b45 : ¬ v 45 := u6x0 (d13756 v h) (neg2 b49) b31 b90 (neg2 b42) (neg2 b57)
  have b84 : v 84 := u4x3 h.g34.c6429 (neg2 b70) b45 b31
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  exact u10x10 (d13755 v h) (neg2 b84) b61 b69 (neg2 b49) b62 b35 (neg2 b5) (neg2 b83) (neg2 b77) (neg2 b48)

theorem d13758 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b83 : v 83 := u4x0 (d13749 v h) b43 b6 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7573 b6 b71 (neg2 b83)
  have b29 : v 29 := u8x0 (d13754 v h) (neg2 b85) b90 (neg2 b5) (neg2 b42) b64 b43 b47
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b31 : ¬ v 31 := u7x0 (d13748 v h) (neg2 b34) (neg2 b5) b71 (neg2 b29) (neg2 b33) (neg2 b48)
  have b68 : ¬ v 68 := u11x1 (d13753 v h) (neg2 b29) (neg2 b85) b90 b71 (neg2 b34) (neg2 b5) (neg2 b42) b64 b43 b47
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b78 : ¬ v 78 := u4x2 (d11638 v h) (neg2 b57) b76 b43
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b49 : ¬ v 49 := u14x0 (d13757 v h) b62 b78 b31 b41 b90 b35 (neg2 b5) (neg2 b83) (neg2 b77) b40 (neg2 b42) (neg2 b57) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b52 : v 52 := u4x1 h.g15.c3093 b31 (neg2 b61) b35
  have b21 : v 21 := u5x1 h.g47.c8220 (neg2 b52) b75 b82 b49
  have b15 : v 15 := u5x1 h.g28.c4629 (neg2 b52) b75 b82 b43
  exact u3x3 (d13234 v h) (neg2 b15) (neg2 b21) (neg2 b42)

theorem d13759 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 35 ∨ v 75 ∨ ¬ v 42 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b49 : v 49 := u4x3 h.g48.c8484 (neg2 b61) b35 (neg2 b84)
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  have b55 : v 55 := u4x2 h.g17.c3309 (neg2 b84) b35 (neg2 b61)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  exact u4x4 h.g44.c7820 (neg2 b55) b41 b75 (neg2 b90)

theorem d13760 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 84 ∨ ¬ v 49 ∨ v 90 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u6x0 (d13756 v h) (neg2 b49) b31 b90 (neg2 b42) (neg2 b57)
  exact u4x4 h.g34.c6429 (neg2 b70) b45 b31 b84

theorem d13761 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 69 ∨ ¬ v 89 ∨ ¬ v 49 ∨ ¬ v 83 ∨ v 63 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d13762 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 5 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b83 : v 83 := u4x0 (d13749 v h) b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b71 : ¬ v 71 := u6x0 (d13759 v h) b35 b75 (neg2 b42) b43 b47
  have b34 : ¬ v 34 := u6x1 (d13758 v h) b71 (neg2 b5) b43 b6 b47
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7573 b6 b71 (neg2 b83)
  have b29 : v 29 := u8x0 (d13754 v h) (neg2 b85) b90 (neg2 b5) (neg2 b42) b64 b43 b47
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b26 : v 26 := u7x0 (d13761 v h) b69 (neg2 b89) (neg2 b49) (neg2 b83) b63 (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b60 : ¬ v 60 := u4x2 h.g12.c2389 b22 b50 b64
  have b61 : v 61 := u4x3 h.g13.c2631 (neg2 b77) b28 b54
  have b56 : v 56 := u5x2 h.g14.c2847 (neg2 b85) b22 b63 b28
  have b53 : ¬ v 53 := u5x2 h.g14.c2856 (neg2 b85) b22 b63 b28
  have b46 : v 46 := u4x0 h.g24.c4106 b47 b60 (neg2 b70)
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  have b32 : v 32 := u4x0 h.g16.c3123 b53 b34 b35
  have b31 : v 31 := u7x0 (d13760 v h) b84 (neg2 b49) b90 (neg2 b42) (neg2 b57) (neg2 b70)
  have b45 : ¬ v 45 := u4x1 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  exact u4x4 h.g33.c6039 (neg2 b56) b45 b75 b38

theorem d13763 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 55 ∨ ¬ v 29 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b45 : ¬ v 45 := u4x1 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  exact u4x4 h.g33.c6012 (neg2 b55) b38 b75 b45

theorem d13764 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 50 ∨ v 41 ∨ v 49 ∨ ¬ v 55 ∨ ¬ v 29 ∨ v 34 ∨ ¬ v 85 ∨ v 90 ∨ ¬ v 5 ∨ v 40 ∨ v 64 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b60 : ¬ v 60 := u4x2 h.g12.c2389 b22 b50 b64
  have b56 : v 56 := u5x2 h.g14.c2847 (neg2 b85) b22 b63 b28
  have b53 : ¬ v 53 := u5x2 h.g14.c2856 (neg2 b85) b22 b63 b28
  have b46 : v 46 := u4x0 h.g24.c4106 b47 b60 (neg2 b70)
  have b82 : v 82 := u4x3 h.g28.c4737 (neg2 b56) b43 b75
  have b32 : v 32 := u4x0 h.g16.c3123 b53 b34 b35
  have b62 : v 62 := u5x3 h.g26.c4422 (neg2 b82) b47 (neg2 b56) b49
  have b30 : ¬ v 30 := u5x0 (d12738 v h) (neg2 b32) b75 (neg2 b55) (neg2 b29)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  have b37 : v 37 := u4x2 h.g32.c5542 (neg2 b61) b30 b90
  have b44 : v 44 := u4x3 h.g32.c5727 (neg2 b68) b30 b84
  have b31 : ¬ v 31 := u6x0 (d13763 v h) (neg2 b32) (neg2 b46) (neg2 b55) (neg2 b29) b75
  have b38 : v 38 := u4x2 h.g34.c6190 (neg2 b61) b31 b90
  have b45 : v 45 := u4x1 h.g34.c6429 (neg2 b70) b31 b84
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d13765 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 88 ∨ v 81 ∨ ¬ v 28 ∨ ¬ v 61 ∨ v 90 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : v 38 := u4x2 h.g34.c6190 (neg2 b61) b31 b90
  have b24 : v 24 := u4x0 h.g33.c5860 b31 b81 b88
  exact u4x4 h.g3.c351 (neg2 b24) (neg2 b38) (neg2 b28) (neg2 b42)

theorem d13766 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 78 ∨ ¬ v 39 ∨ ¬ v 46 ∨ v 71 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b2 : ¬ v 2 := u4x0 h.g0.c95 (neg2 b37) (neg2 b7) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g4.c428 (neg2 b37) (neg2 b39) (neg2 b46)
  exact u4x4 h.g31.c5142 b2 b71 b78 b44

theorem d13767 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 5 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b49 : ¬ v 49 := u5x0 (d13762 v h) (neg2 b5) b43 b6 b47
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b83 : v 83 := u4x0 (d13749 v h) b43 b6 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b71 : ¬ v 71 := u6x0 (d13759 v h) b35 b75 (neg2 b42) b43 b47
  have b34 : ¬ v 34 := u6x1 (d13758 v h) b71 (neg2 b5) b43 b6 b47
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7573 b6 b71 (neg2 b83)
  have b29 : v 29 := u8x0 (d13754 v h) (neg2 b85) b90 (neg2 b5) (neg2 b42) b64 b43 b47
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b26 : ¬ v 26 := u14x0 (d13764 v h) b50 b41 b49 (neg2 b55) (neg2 b29) b34 (neg2 b85) b90 (neg2 b5) b40 b64 b43 b47
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b67 : ¬ v 67 := u4x3 h.g14.c2972 (neg2 b89) b26 b63
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b46 : v 46 := u4x1 h.g38.c7068 (neg2 b70) (neg2 b74) b84
  have b39 : v 39 := u4x0 h.g20.c3625 b40 b41 b67
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  have b53 : v 53 := u4x1 h.g4.c499 b4 (neg2 b57) b67
  have b81 : ¬ v 81 := u5x3 h.g36.c6718 (neg2 b57) b4 (neg2 b74) b90
  have b68 : v 68 := u5x4 h.g5.c610 (neg2 b74) b4 b54 b6
  have b88 : ¬ v 88 := u4x3 h.g37.c7022 (neg2 b68) b32 b84
  have b78 : ¬ v 78 := u5x3 h.g28.c4659 (neg2 b53) b22 b75 b43
  have b31 : v 31 := u7x0 (d13765 v h) b88 b81 (neg2 b28) (neg2 b61) b90 (neg2 b42)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b45 : v 45 := u4x3 h.g33.c6012 (neg2 b55) b38 b75
  have b37 : ¬ v 37 := u6x0 (d13766 v h) b78 (neg2 b39) (neg2 b46) b71 (neg2 b42)
  have b44 : v 44 := u4x3 h.g32.c5364 (neg2 b55) b37 b75
  have b30 : v 30 := u4x1 h.g32.c5542 (neg2 b61) b37 b90
  exact u4x4 h.g3.c406 (neg2 b30) (neg2 b44) (neg2 b31) (neg2 b45)

theorem d13768 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 41 ∨ ¬ v 61 ∨ v 84 ∨ v 90 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b46 : v 46 := u4x1 h.g38.c7068 (neg2 b70) (neg2 b74) b84
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b32 : v 32 := u5x1 h.g36.c6829 (neg2 b61) (neg2 b74) b39 b90
  have b4 : v 4 := u5x1 h.g36.c6721 (neg2 b57) (neg2 b74) b39 b90
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d13769 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b83 : v 83 := u4x0 (d13749 v h) b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b71 : ¬ v 71 := u6x0 (d13759 v h) b35 b75 (neg2 b42) b43 b47
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7573 b6 b71 (neg2 b83)
  have b34 : ¬ v 34 := u6x1 (d13758 v h) b71 (neg2 b5) b43 b6 b47
  have b29 : v 29 := u8x0 (d13754 v h) (neg2 b85) b90 (neg2 b5) (neg2 b42) b64 b43 b47
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b49 : ¬ v 49 := u5x0 (d13762 v h) (neg2 b5) b43 b6 b47
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b41 : v 41 := u5x0 (d13767 v h) (neg2 b5) b43 b6 b47
  have b74 : ¬ v 74 := u9x0 (d13768 v h) (neg2 b41) (neg2 b61) b84 b90 (neg2 b5) (neg2 b33) (neg2 b57) (neg2 b48)
  have b81 : v 81 := u7x5 (d9501 v h) b74 b40 b47 (neg2 b33) (neg2 b29) (neg2 b85)
  have b32 : v 32 := u4x1 h.g37.c6835 (neg2 b61) (neg2 b81) b90
  have b30 : ¬ v 30 := u5x0 (d12738 v h) (neg2 b32) b75 (neg2 b55) (neg2 b29)
  have b37 : v 37 := u4x2 h.g32.c5542 (neg2 b61) b30 b90
  have b44 : v 44 := u4x1 h.g32.c5781 (neg2 b70) b30 b84
  exact u4x4 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b41) (neg2 b48)

theorem d13770 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b42 : v 42 := u4x0 (d13741 v h) b43 b6 b47
  have b40 : ¬ v 40 := u5x0 (d13744 v h) (neg2 b42) b64 b43 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b83 : v 83 := u4x0 (d13749 v h) b43 b6 b47
  have b5 : ¬ v 5 := u4x0 (d13769 v h) b43 b6 b47
  have b76 : v 76 := u5x2 h.g39.c7200 (neg2 b57) b5 b40 b47
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b35 : v 35 := u6x1 (d13759 v h) (neg2 b71) b75 (neg2 b42) b43 b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3944 b40 b63 (neg2 b69)
  have b41 : v 41 := u4x1 h.g21.c3788 (neg2 b76) b40 (neg2 b69)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g43.c7690 b6 (neg2 b76) (neg2 b83) b89
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d13772 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 35 ∨ ¬ v 83 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u3x0 (d13258 v h) (neg2 b43) (neg2 b48)
  have b55 : ¬ v 55 := u5x0 h.g44.c7816 b41 b75 (neg2 b83) b89
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b34 : v 34 := u4x1 h.g17.c3285 (neg2 b83) b55 b35
  have b29 : v 29 := u4x0 h.g15.c3037 b50 (neg2 b61) b64
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d13773 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 83 ∨ ¬ v 71 ∨ ¬ v 61 ∨ v 63 ∨ v 75 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : ¬ v 41 := u3x0 (d13258 v h) (neg2 b43) (neg2 b48)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b89 : v 89 := u8x0 (d13772 v h) b35 (neg2 b83) (neg2 b61) b75 (neg2 b43) b6 (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b32 : ¬ v 32 := u5x0 (d13572 v h) (neg2 b43) b75 (neg2 b56) (neg2 b29)
  have b46 : v 46 := u4x3 h.g37.c7023 (neg2 b68) b32 b84
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13774 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 71 ∨ ¬ v 61 ∨ v 63 ∨ v 75 ∨ ¬ v 77 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : ¬ v 41 := u3x0 (d13258 v h) (neg2 b43) (neg2 b48)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b35 : v 35 := u11x0 (d13773 v h) (neg2 b83) (neg2 b71) (neg2 b61) b63 b75 (neg2 b77) b40 (neg2 b43) b6 (neg2 b48)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b64 : ¬ v 64 := u4x3 h.g7.c872 (neg2 b83) b6 b5
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b50 : v 50 := u4x1 h.g15.c3037 b29 (neg2 b61) b64
  have b89 : ¬ v 89 := u4x0 h.g22.c3944 b40 b63 (neg2 b69)
  exact u5x5 h.g43.c7681 (neg2 b50) b6 b75 (neg2 b83) b89

theorem d13775 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 61 ∨ v 63 ∨ v 75 ∨ ¬ v 77 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : ¬ v 41 := u3x0 (d13258 v h) (neg2 b43) (neg2 b48)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b83 : ¬ v 83 := u11x0 (d13774 v h) (neg2 b71) (neg2 b61) b63 b75 (neg2 b77) (neg2 b33) b40 (neg2 b43) b6 (neg2 b48)
  have b35 : v 35 := u5x1 h.g48.c8472 (neg2 b61) (neg2 b77) b83 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b64 : ¬ v 64 := u4x1 (d11735 v h) (neg2 b71) b5 b6
  have b50 : ¬ v 50 := u5x0 h.g43.c7685 b6 b75 b41 (neg2 b90)
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d13776 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 84 ∨ v 90 ∨ ¬ v 61 ∨ ¬ v 43 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13777 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u3x0 (d13770 v h) b6 b47
  have b41 : ¬ v 41 := u3x0 (d13258 v h) (neg2 b43) (neg2 b48)
  have b40 : ¬ v 40 := u6x4 (d11487 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b48)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b71 : ¬ v 71 := u10x0 (d13775 v h) (neg2 b61) b63 b75 (neg2 b77) (neg2 b33) b40 (neg2 b43) b6 (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b89 : v 89 := u8x0 (d13772 v h) b35 (neg2 b83) (neg2 b61) b75 (neg2 b43) b6 (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b32 : v 32 := u6x0 (d13776 v h) b84 b90 (neg2 b61) (neg2 b43) (neg2 b70)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g36.c6660 (neg2 b55) b39 b75 b46

theorem d13778 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 4 ∨ ¬ v 5 ∨ v 71 ∨ v 84 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b81 : ¬ v 81 := u4x2 h.g34.c6441 b4 b71 b46
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d13779 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 35 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b4 : ¬ v 4 := u7x0 (d12215 v h) (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b33) (neg2 b48) (neg2 b42)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b46 : v 46 := u6x0 (d13778 v h) b4 (neg2 b5) b71 b84 b47
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b88 : ¬ v 88 := u4x3 h.g36.c6659 (neg2 b55) b39 b75
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  have b27 : v 27 := u4x0 h.g43.c7672 b34 (neg2 b83) b88
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d13781 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 30 ∨ ¬ v 37 ∨ v 74 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : ¬ v 24 := u4x0 h.g2.c328 (neg2 b31) (neg2 b26) (neg2 b33)
  have b45 : ¬ v 45 := u4x1 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  have b38 : ¬ v 38 := u4x3 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b31)
  exact u4x4 h.g33.c5850 b24 b74 b38 b45

theorem d13782 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 85 ∨ v 78 ∨ v 84 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b3 : v 3 := u4x0 h.g33.c5806 b31 b78 b85
  have b45 : v 45 := u4x1 h.g34.c6429 (neg2 b70) b31 b84
  exact u4x4 h.g1.c119 (neg2 b3) (neg2 b45) (neg2 b6) (neg2 b48)

theorem d13783 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 31 ∨ v 74 ∨ v 85 ∨ v 78 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 42 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b2 : ¬ v 2 := u4x0 h.g0.c95 (neg2 b37) (neg2 b7) (neg2 b42)
  have b30 : ¬ v 30 := u8x1 (d13781 v h) (neg2 b31) (neg2 b37) b74 (neg2 b32) (neg2 b26) (neg2 b46) (neg2 b33)
  exact u4x4 h.g31.c5158 b2 b30 b78 b85

theorem d13784 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 26 ∨ ¬ v 46 ∨ v 35 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b71 : v 71 := u6x0 (d13779 v h) b35 (neg2 b43) b41 b40 b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b88 : ¬ v 88 := u4x3 h.g36.c6659 (neg2 b55) b39 b75
  have b32 : v 32 := u6x0 (d13776 v h) b84 b90 (neg2 b61) (neg2 b43) (neg2 b70)
  have b34 : ¬ v 34 := u4x2 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c402 (neg2 b43) (neg2 b32) (neg2 b46)
  have b27 : v 27 := u4x0 h.g43.c7672 b34 (neg2 b83) b88
  have b78 : ¬ v 78 := u5x3 h.g29.c4882 (neg2 b61) b29 (neg2 b71) b90
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b85 : ¬ v 85 := u5x4 h.g30.c5042 (neg2 b67) b22 (neg2 b71) b84
  have b74 : ¬ v 74 := u4x1 h.g34.c6448 b4 (neg2 b81) b85
  have b31 : v 31 := u5x0 (d13782 v h) b85 b78 b84 b47
  have b37 : ¬ v 37 := u10x0 (d13783 v h) (neg2 b31) b74 b85 b78 (neg2 b32) (neg2 b26) (neg2 b46) (neg2 b42) (neg2 b33)
  have b44 : v 44 := u4x3 h.g32.c5364 (neg2 b55) b37 b75
  have b30 : v 30 := u4x1 h.g32.c5542 (neg2 b61) b37 b90
  exact u4x4 h.g3.c407 (neg2 b30) (neg2 b44) (neg2 b32) (neg2 b46)

theorem d13785 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 46 ∨ v 35 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b55 : ¬ v 55 := u8x0 (d13784 v h) (neg2 b26) (neg2 b46) b35 (neg2 b43) b41 b40 b47
  have b34 : v 34 := u4x1 h.g17.c3283 (neg2 b83) b55 b69
  have b27 : v 27 := u4x1 h.g14.c2798 (neg2 b83) b55 (neg2 b67)
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d13786 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 35 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b71 : v 71 := u6x0 (d13779 v h) b35 (neg2 b43) b41 b40 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b26 : ¬ v 26 := u7x0 (d13785 v h) (neg2 b46) b35 (neg2 b43) b41 b40 b47
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  have b85 : v 85 := u4x3 h.g35.c6451 b4 (neg2 b74) b39
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  exact u5x5 h.g30.c5042 (neg2 b67) b22 (neg2 b71) b84 (neg2 b85)

theorem d13787 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 60 ∨ ¬ v 83 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 33 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b34 : ¬ v 34 := u4x3 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27)
  have b54 : v 54 := u4x2 h.g13.c2634 (neg2 b77) b28 (neg2 b60)
  exact u4x4 h.g17.c3294 (neg2 b83) b34 (neg2 b54) b35

theorem d13788 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 88 ∨ v 25 ∨ ¬ v 60 ∨ ¬ v 32 ∨ v 46 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 63 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 77 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b56 : v 56 := u5x2 h.g14.c2927 (neg2 b88) b25 b63 (neg2 b67)
  have b81 : ¬ v 81 := u5x3 h.g36.c6683 (neg2 b56) b46 b75 (neg2 b88)
  have b29 : ¬ v 29 := u5x4 (d13572 v h) (neg2 b32) (neg2 b43) b75 (neg2 b56)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  exact u5x5 h.g12.c2471 (neg2 b71) b22 b54 (neg2 b60) (neg2 b67)

theorem d13789 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 31 ∨ ¬ v 55 ∨ ¬ v 45 ∨ v 90 ∨ ¬ v 61 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u4x3 h.g32.c5364 (neg2 b55) b37 b75
  have b30 : v 30 := u4x1 h.g32.c5542 (neg2 b61) b37 b90
  exact u4x4 h.g3.c406 (neg2 b30) (neg2 b44) (neg2 b31) (neg2 b45)

theorem d13790 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b71 : v 71 := u6x0 (d13779 v h) b35 (neg2 b43) b41 b40 b47
  have b46 : ¬ v 46 := u6x0 (d13786 v h) b35 (neg2 b43) b41 b40 b47
  have b32 : v 32 := u4x2 h.g38.c7077 (neg2 b70) b46 b84
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b25 : ¬ v 25 := u4x0 h.g2.c331 (neg2 b32) (neg2 b26) (neg2 b33)
  have b27 : ¬ v 27 := u8x0 (d13787 v h) (neg2 b26) (neg2 b60) (neg2 b83) b35 (neg2 b77) (neg2 b33) (neg2 b6)
  have b90 : ¬ v 90 := u4x3 h.g43.c7658 b27 b74 b41
  have b88 : v 88 := u4x3 h.g42.c7654 b27 b74 (neg2 b83)
  have b67 : ¬ v 67 := u15x0 (d13788 v h) (neg2 b88) b25 (neg2 b60) (neg2 b32) b46 (neg2 b71) b35 (neg2 b43) (neg2 b42) b63 (neg2 b61) b75 (neg2 b77) b49
  have b39 : v 39 := u4x0 h.g20.c3625 b40 b41 b67
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b29 : ¬ v 29 := u3x2 (d13230 v h) (neg2 b32) (neg2 b39)
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b78 : ¬ v 78 := u5x3 h.g29.c4882 (neg2 b61) b29 (neg2 b71) b90
  have b82 : v 82 := u5x3 h.g35.c6518 (neg2 b50) b4 b75 (neg2 b88)
  have b81 : ¬ v 81 := u5x3 h.g35.c6522 (neg2 b50) b4 b75 b46
  have b28 : v 28 := u4x1 h.g13.c2634 (neg2 b77) b54 (neg2 b60)
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b45 : v 45 := u7x0 (d12227 v h) b81 (neg2 b26) b74 (neg2 b33) (neg2 b70) b84
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b69 : ¬ v 69 := u5x4 h.g21.c3785 (neg2 b76) b41 b40 (neg2 b62)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b85 : ¬ v 85 := u4x3 h.g27.c4565 b22 b29 b81
  have b55 : v 55 := u4x2 h.g14.c2797 (neg2 b83) b27 b69
  have b31 : v 31 := u4x1 h.g34.c6190 (neg2 b61) b38 b90
  have b37 : v 37 := u7x0 (d13789 v h) (neg2 b31) (neg2 b55) (neg2 b45) b90 (neg2 b61) b75
  have b2 : ¬ v 2 := u4x0 h.g0.c95 (neg2 b37) (neg2 b7) (neg2 b42)
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b37) (neg2 b32) (neg2 b39)
  exact u4x4 h.g31.c5158 b2 b30 b78 b85

theorem d13791 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 28 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b84 : ¬ v 84 := u4x2 h.g46.c8151 b28 (neg2 b77) b49
  have b81 : v 81 := u4x2 h.g46.c8148 b28 (neg2 b77) b49
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : v 35 := u5x0 (d13790 v h) (neg2 b43) b41 b40 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b32 : v 32 := u6x0 (d13776 v h) b84 b90 (neg2 b61) (neg2 b43) (neg2 b70)
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b62 : v 62 := u5x3 h.g6.c811 (neg2 b81) b4 b5 b69
  have b46 : v 46 := u4x3 h.g36.c6660 (neg2 b55) b39 b75
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  have b85 : ¬ v 85 := u4x3 h.g31.c5078 (neg2 b68) b29 b84
  have b31 : v 31 := u5x0 (d13782 v h) b85 b78 b84 b47
  have b38 : ¬ v 38 := u4x1 h.g3.c393 (neg2 b31) (neg2 b35) (neg2 b42)
  have b45 : ¬ v 45 := u4x1 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  exact u4x4 h.g33.c6012 (neg2 b55) b38 b75 b45

theorem d13792 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b35 : v 35 := u5x0 (d13790 v h) (neg2 b43) b41 b40 b47
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b83 : ¬ v 83 := u6x0 (d13791 v h) b28 (neg2 b43) b41 b40 b47
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b60 : ¬ v 60 := u5x0 h.g48.c8445 b28 (neg2 b77) b83 b49
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b46 : v 46 := u4x0 h.g24.c4106 b47 b60 (neg2 b70)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b11 : ¬ v 11 := u4x0 h.g2.c227 (neg2 b46) (neg2 b13) (neg2 b48)
  have b12 : ¬ v 12 := u4x0 h.g1.c166 (neg2 b26) (neg2 b13) (neg2 b27)
  exact u4x4 h.g9.c1164 b11 b12 b60 b14

theorem d13793 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 74 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 61 ∨ v 75 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b55 : ¬ v 55 := u4x0 h.g44.c7820 b41 b75 (neg2 b90)
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  have b78 : ¬ v 78 := u5x0 h.g16.c3148 b29 b55 b34 b69
  have b39 : v 39 := u5x1 h.g20.c3733 (neg2 b74) b40 b41 b68
  exact u6x6 (d10414 v h) (neg2 b39) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)

theorem d13794 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b35 : v 35 := u5x0 (d13790 v h) (neg2 b43) b41 b40 b47
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b26 : ¬ v 26 := u5x0 (d13792 v h) (neg2 b43) b41 b40 b47
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b83 : v 83 := u9x0 (d13793 v h) (neg2 b74) b34 (neg2 b35) (neg2 b42) b41 (neg2 b61) b75 b40
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b28 : v 28 := u6x1 (d13791 v h) (neg2 b83) (neg2 b43) b41 b40 b47
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b88 : v 88 := u4x3 h.g43.c7672 b27 b34 (neg2 b83)
  have b69 : v 69 := u4x3 h.g14.c2815 (neg2 b83) b27 b26
  have b4 : v 4 := u4x0 h.g34.c6446 (neg2 b74) b78 (neg2 b88)
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d13795 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 83 ∨ v 26 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d13794 v h) b41 b40 b47
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b76 : v 76 := u5x2 h.g39.c7200 (neg2 b57) b5 b40 b47
  have b28 : v 28 := u4x0 h.g46.c8151 (neg2 b77) (neg2 b84) b49
  have b69 : ¬ v 69 := u4x3 h.g21.c3788 (neg2 b76) b41 b40
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  exact u4x4 h.g14.c2815 (neg2 b83) b27 b26 b69

theorem d13796 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 26 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : ¬ v 43 := u4x0 (d13794 v h) b41 b40 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b63 : ¬ v 63 := u4x3 h.g25.c4299 (neg2 b77) b49 b47
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u6x0 (d13795 v h) (neg2 b83) b26 b41 b40 b47
  have b71 : ¬ v 71 := u6x0 (d13759 v h) b35 b75 (neg2 b42) b43 b47
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b89 : v 89 := u5x4 h.g44.c7816 (neg2 b55) b41 b75 (neg2 b83)
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13797 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b83 : ¬ v 83 := u5x0 (d13796 v h) b26 b41 b40 b47
  have b35 : v 35 := u5x1 h.g48.c8472 (neg2 b61) (neg2 b77) b83 b49
  have b34 : v 34 := u9x2 (d13793 v h) b83 (neg2 b74) (neg2 b35) (neg2 b42) b41 (neg2 b61) b75 b40
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d13798 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 61 ∨ ¬ v 77 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u5x1 h.g48.c8472 (neg2 b61) (neg2 b77) b83 b49
  have b29 : v 29 := u4x1 h.g29.c4890 (neg2 b61) b83 b43
  exact u3x3 (d13256 v h) (neg2 b35) (neg2 b42) (neg2 b29)

theorem d13799 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b26 : v 26 := u4x0 (d13797 v h) b41 b40 b47
  have b43 : ¬ v 43 := u4x0 (d13794 v h) b41 b40 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  exact u4x4 h.g46.c8151 b28 (neg2 b77) (neg2 b84) b49

theorem d13800 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b61 : v 61 := u5x1 (d13153 v h) b47 b49 b40 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b43 : ¬ v 43 := u4x0 (d13794 v h) b41 b40 b47
  have b26 : v 26 := u4x0 (d13797 v h) b41 b40 b47
  have b83 : v 83 := u6x0 (d13798 v h) b43 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b35 : ¬ v 35 := u4x0 (d13799 v h) b41 b40 b47
  have b71 : ¬ v 71 := u6x0 (d13759 v h) b35 b75 (neg2 b42) b43 b47
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d13801 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b41 : v 41 := u3x0 (d13800 v h) b40 b47
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b62 : ¬ v 62 := u4x0 h.g48.c8505 b42 (neg2 b77) b49
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b71 : v 71 := u6x2 (d10326 v h) b47 b62 b43 b5 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 h.g26.c4484 b49 b47 b62 (neg2 b70)
  exact u4x4 h.g31.c5124 (neg2 b70) b43 (neg2 b71) b84

theorem d13802 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 41 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : v 71 := u6x2 (d10326 v h) b47 b62 b43 b5 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 h.g26.c4484 b49 b47 b62 (neg2 b70)
  exact u4x4 h.g31.c5124 (neg2 b70) b43 (neg2 b71) b84

theorem d13803 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b62 : v 62 := u3x0 (d13802 v h) (neg2 b41) b47
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b68 : v 68 := u5x1 (d13718 v h) b5 b78 (neg2 b57) b47
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  exact u4x4 h.g15.c3038 b29 b50 (neg2 b61) (neg2 b68)

theorem d13805 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 77 ∨ v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b41 : ¬ v 41 := u2x0 (d13803 v h) b47
  have b43 : ¬ v 43 := u6x1 (d11487 v h) b47 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g40.c7319 (neg2 b61) b33 (neg2 b89)
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  have b56 : ¬ v 56 := u16x11 (d13729 v h) b78 b49 b77 (neg2 b61) (neg2 b29) (neg2 b5) (neg2 b69) b90 (neg2 b83) b55 (neg2 b40) (neg2 b91) (neg2 b76) b63 b47
  exact u4x4 h.g22.c3981 (neg2 b91) b42 b56 b63

theorem d13806 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b41 : ¬ v 41 := u2x0 (d13803 v h) b47
  have b43 : ¬ v 43 := u6x1 (d11487 v h) b47 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b61 : ¬ v 61 := u4x0 (d13805 v h) b77 b42 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b4 : ¬ v 4 := u7x0 (d13733 v h) b90 (neg2 b62) (neg2 b5) b83 (neg2 b35) (neg2 b40)
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  have b81 : ¬ v 81 := u5x0 h.g6.c796 b4 b55 (neg2 b57) b69
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d13807 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b41 : ¬ v 41 := u2x0 (d13803 v h) b47
  have b43 : ¬ v 43 := u6x1 (d11487 v h) b47 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u2x0 (d13777 v h) b47
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u3x0 (d13806 v h) b42 b47
  have b62 : ¬ v 62 := u4x0 h.g48.c8505 b42 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 h.g26.c4484 b49 b47 b62 (neg2 b70)
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b33 : v 33 := u5x2 h.g42.c7562 (neg2 b70) b47 b84 (neg2 b89)
  exact u3x3 (d13237 v h) (neg2 b33) (neg2 b40) (neg2 b29)

theorem d13808 (v : Nat → Prop) (h : Inputs v) : v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected z
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : v 40 := u2x0 (d13801 v h) b47
  have b41 : ¬ v 41 := u2x0 (d13803 v h) b47
  have b43 : ¬ v 43 := u6x1 (d11487 v h) b47 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b42 : v 42 := u2x0 (d13807 v h) b47
  have b64 : v 64 := u5x2 (d13744 v h) (neg2 b40) (neg2 b42) b43 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b71 : ¬ v 71 := u4x3 (d11653 v h) (neg2 b64) (neg2 b57) b5
  have b78 : ¬ v 78 := u4x2 (d11740 v h) (neg2 b64) (neg2 b57) b5
  exact u4x4 h.g38.c7086 b5 b71 b78 b47

theorem d13809 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 40 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b48 : v 48 := u4x3 h.g25.c4284 (neg2 b77) b49 b54
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g48.c8484 (neg2 b61) b35 b49
  exact u4x4 h.g31.c5133 (neg2 b70) b43 b29 b84

theorem d13810 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ v 5 ∨ v 43 ∨ v 49 ∨ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b63 : ¬ v 63 := u4x0 h.g49.c8529 b49 (neg2 b77) (neg2 b84)
  exact u4x4 (d11553 v h) (neg2 b64) b63 b5 (neg2 b85)

theorem d13811 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : ¬ v 33 := u6x0 (d13809 v h) (neg2 b40) b49 b34 (neg2 b77) (neg2 b42)
  have b29 : v 29 := u7x0 (d13810 v h) b33 b5 b43 b49 b34 (neg2 b77)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  exact u5x5 h.g25.c4276 (neg2 b77) b49 b54 b61 b68

theorem d13812 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ v 49 ∨ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  exact u5x5 h.g25.c4276 (neg2 b77) b49 b54 b61 b68

theorem d13813 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  exact u4x4 h.g25.c4284 (neg2 b77) b49 b54 b48

theorem d13814 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 29 ∨ v 33 ∨ ¬ v 48 ∨ v 40 ∨ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b6 : v 6 := u5x1 h.g44.c7892 (neg2 b64) b34 b41 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b85 : v 85 := u5x3 (d12058 v h) b33 b40 (neg2 b6) (neg2 b48)
  exact u4x4 h.g29.c4889 (neg2 b61) b29 b83 (neg2 b85)

theorem d13815 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u5x0 (d13813 v h) b49 b34 (neg2 b77) b41
  have b40 : ¬ v 40 := u5x0 (d13811 v h) b49 b34 (neg2 b77) (neg2 b42)
  have b35 : v 35 := u5x0 (d13812 v h) b33 b49 b34 (neg2 b77)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b61 : ¬ v 61 := u7x0 (d13814 v h) b29 b33 (neg2 b48) b40 b34 b41
  have b54 : v 54 := u5x2 h.g25.c4276 (neg2 b77) b49 b61 b68
  have b56 : ¬ v 56 := u4x2 h.g25.c4287 (neg2 b77) b49 b61
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b69 : ¬ v 69 := u5x4 h.g22.c3932 (neg2 b89) b40 b56 b41
  have b5 : v 5 := u5x1 h.g41.c7406 (neg2 b64) b33 b40 (neg2 b89)
  have b84 : ¬ v 84 := u7x3 (d12112 v h) (neg2 b89) (neg2 b7) (neg2 b48) (neg2 b47) b33 b40
  have b78 : ¬ v 78 := u5x0 h.g16.c3166 b29 b33 b34 b69
  have b6 : ¬ v 6 := u6x1 (d12046 v h) (neg2 b5) (neg2 b7) (neg2 b48) (neg2 b35) (neg2 b42)
  have b85 : ¬ v 85 := u4x0 (d11712 v h) b29 b84 (neg2 b64)
  exact u4x4 h.g42.c7588 b6 b34 b78 b85

theorem d13816 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 63 ∨ ¬ v 89 ∨ ¬ v 54 ∨ ¬ v 33 ∨ ¬ v 70 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u5x0 (d13811 v h) b49 b34 (neg2 b77) (neg2 b42)
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b64 : ¬ v 64 := u4x3 h.g8.c1028 (neg2 b89) b5 b63
  have b29 : v 29 := u4x0 h.g15.c3049 (neg2 b54) b34 b64
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  exact u4x4 h.g31.c5124 (neg2 b70) b43 (neg2 b71) b84

theorem d13817 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 89 ∨ ¬ v 42 ∨ ¬ v 54 ∨ ¬ v 33 ∨ ¬ v 70 ∨ v 49 ∨ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u10x0 (d13816 v h) b63 (neg2 b89) (neg2 b54) (neg2 b33) (neg2 b70) b49 b34 (neg2 b77) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b29 : v 29 := u4x0 h.g15.c3051 (neg2 b54) b34 b35
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d13818 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u6x0 (d13815 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b48 : v 48 := u5x0 (d13813 v h) b49 b34 (neg2 b77) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d13811 v h) b49 b34 (neg2 b77) (neg2 b42)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b69 : ¬ v 69 := u4x3 h.g22.c3950 (neg2 b89) b40 b41
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  exact u9x9 (d13817 v h) b63 (neg2 b89) (neg2 b42) (neg2 b54) (neg2 b33) (neg2 b70) b49 b34 (neg2 b77)

theorem d13819 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 89 ∨ ¬ v 61 ∨ ¬ v 33 ∨ ¬ v 48 ∨ v 40 ∨ v 49 ∨ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : v 35 := u4x1 h.g48.c8481 (neg2 b61) b83 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b75 : ¬ v 75 := u4x1 h.g38.c7100 b5 b40 (neg2 b89)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b74 : ¬ v 74 := u9x1 (d13793 v h) b83 b34 (neg2 b35) (neg2 b42) b41 (neg2 b61) b75 b40
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  exact u4x4 h.g39.c7172 b26 b74 b40 (neg2 b89)

theorem d13820 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 35 ∨ v 54 ∨ ¬ v 33 ∨ ¬ v 48 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d13821 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 83 ∨ v 69 ∨ ¬ v 89 ∨ v 63 ∨ v 54 ∨ ¬ v 33 ∨ ¬ v 48 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b6 : v 6 := u4x1 h.g7.c871 (neg2 b83) b5 b69
  have b26 : ¬ v 26 := u6x0 (d13820 v h) (neg2 b35) b54 (neg2 b33) (neg2 b48) (neg2 b77)
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13822 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 84 ∨ v 35 ∨ v 90 ∨ ¬ v 55 ∨ ¬ v 83 ∨ v 69 ∨ ¬ v 89 ∨ ¬ v 61 ∨ ¬ v 33 ∨ ¬ v 48 ∨ v 40 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b43 : v 43 := u4x1 h.g31.c5133 (neg2 b70) b29 b84
  have b6 : v 6 := u4x1 h.g7.c862 (neg2 b83) (neg2 b50) b69
  have b32 : v 32 := u6x0 (d13776 v h) b84 b90 (neg2 b61) (neg2 b43) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b75 : ¬ v 75 := u4x1 h.g38.c7100 b5 b40 (neg2 b89)
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b39 : v 39 := u4x1 h.g36.c6660 (neg2 b55) b75 b46
  have b26 : v 26 := u4x0 h.g39.c7172 b74 b40 (neg2 b89)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b81 : ¬ v 81 := u5x3 h.g35.c6522 (neg2 b50) b4 b75 b46
  have b45 : v 45 := u7x0 (d12227 v h) b81 (neg2 b26) b74 (neg2 b33) (neg2 b70) b84
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  exact u4x4 h.g34.c6190 (neg2 b61) b31 b38 b90

theorem d13823 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ v 54 ∨ ¬ v 48 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d13824 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b54 : ¬ v 54 := u6x0 (d13818 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b63 : ¬ v 63 := u4x3 h.g25.c4281 (neg2 b77) b49 b54
  have b33 : v 33 := u6x0 (d13815 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b48 : v 48 := u5x0 (d13813 v h) b49 b34 (neg2 b77) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d13811 v h) b49 b34 (neg2 b77) (neg2 b42)
  have b69 : ¬ v 69 := u4x3 h.g22.c3950 (neg2 b89) b40 b41
  have b83 : v 83 := u10x0 (d13819 v h) (neg2 b89) (neg2 b61) (neg2 b33) (neg2 b48) b40 b49 b34 (neg2 b42) b41
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b35 : ¬ v 35 := u9x0 (d13821 v h) (neg2 b83) b69 (neg2 b89) b63 b54 (neg2 b33) (neg2 b48) (neg2 b77)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b29 : v 29 := u13x0 (d13822 v h) b84 b35 b90 (neg2 b55) (neg2 b83) b69 (neg2 b89) (neg2 b61) (neg2 b33) (neg2 b48) b40 (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b5 : v 5 := u4x0 h.g38.c7091 b71 b40 (neg2 b89)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b26 : ¬ v 26 := u5x0 (d13823 v h) (neg2 b5) b54 (neg2 b48) (neg2 b77)
  have b74 : v 74 := u4x1 h.g39.c7172 b26 b40 (neg2 b89)
  have b75 : ¬ v 75 := u4x1 h.g39.c7181 b26 b40 (neg2 b89)
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b46 : v 46 := u4x1 h.g38.c7068 (neg2 b70) (neg2 b74) b84
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b68 : v 68 := u5x4 h.g5.c607 (neg2 b74) b4 b54 (neg2 b57)
  have b81 : ¬ v 81 := u5x3 h.g36.c6718 (neg2 b57) b4 (neg2 b74) b90
  have b91 : v 91 := u5x4 h.g37.c7012 (neg2 b68) b32 (neg2 b74) b84
  have b88 : ¬ v 88 := u5x4 h.g37.c7013 (neg2 b68) b32 (neg2 b74) b84
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b31 : v 31 := u7x0 (d13765 v h) b88 b81 (neg2 b28) (neg2 b61) b90 (neg2 b42)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  exact u4x4 h.g33.c6039 (neg2 b56) b45 b75 b38

theorem d13825 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 55 ∨ ¬ v 61 ∨ v 49 ∨ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  exact u4x4 h.g17.c3285 (neg2 b83) b34 b55 b35

theorem d13826 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 35 ∨ v 89 ∨ ¬ v 61 ∨ ¬ v 70 ∨ v 40 ∨ v 49 ∨ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b76 : ¬ v 76 := u5x1 (d10180 v h) b89 (neg2 b83) b34 b41
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b85 : v 85 := u6x1 (d10414 v h) (neg2 b39) b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b84 : ¬ v 84 := u5x0 h.g26.c4466 b49 b55 b62 (neg2 b70)
  have b43 : v 43 := u5x1 h.g31.c5132 (neg2 b70) b29 b84 (neg2 b85)
  exact u6x6 (d13776 v h) b32 b84 b90 (neg2 b61) (neg2 b43) (neg2 b70)

theorem d13827 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u5x0 (d13811 v h) b49 b34 (neg2 b77) (neg2 b42)
  have b48 : v 48 := u5x0 (d13813 v h) b49 b34 (neg2 b77) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : v 33 := u6x0 (d13815 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13818 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b89 : ¬ v 89 := u6x0 (d13824 v h) b49 b34 (neg2 b77) (neg2 b42) b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b35 : v 35 := u6x0 (d13825 v h) b55 (neg2 b61) b49 b34 (neg2 b77)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u10x0 (d13826 v h) (neg2 b35) b89 (neg2 b61) (neg2 b70) b40 b49 b34 (neg2 b42) b41
  have b43 : v 43 := u6x1 (d13798 v h) b83 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b6 : v 6 := u4x0 h.g42.c7595 b34 b41 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b12 : ¬ v 12 := u4x0 h.g2.c229 (neg2 b47) (neg2 b13) (neg2 b48)
  have b57 : ¬ v 57 := u4x0 (d11634 v h) (neg2 b71) b68 b5
  exact u4x4 h.g8.c1110 b8 b12 b57 b14

theorem d13828 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 49 ∨ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  exact u4x4 h.g30.c4944 (neg2 b63) b43 b29 b83

theorem d13829 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 83 ∨ v 84 ∨ v 89 ∨ v 35 ∨ v 5 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b70 : ¬ v 70 := u4x0 h.g31.c5133 b43 b29 b84
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b82 : v 82 := u4x2 (d11716 v h) b89 (neg2 b50) b29
  have b71 : ¬ v 71 := u4x0 (d11616 v h) b68 b61 (neg2 b50)
  have b85 : ¬ v 85 := u4x2 (d11552 v h) b63 (neg2 b50) b70
  exact u4x4 h.g38.c7087 b5 b71 (neg2 b82) b85

theorem d13830 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 54 ∨ v 40 ∨ v 43 ∨ ¬ v 49 ∨ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  exact u5x5 h.g24.c4120 (neg2 b71) b43 b54 b48 b68

theorem d13831 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 83 ∨ v 84 ∨ ¬ v 85 ∨ v 5 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  have b70 : ¬ v 70 := u4x0 h.g31.c5124 b43 (neg2 b71) b84
  exact u4x4 (d11554 v h) b63 b5 b70 (neg2 b85)

theorem d13832 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 89 ∨ v 54 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u5x0 (d13827 v h) b34 (neg2 b77) (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b29 : v 29 := u8x0 (d13829 v h) b83 b84 b89 b35 b5 b43 b34
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b48 : v 48 := u4x1 h.g45.c8055 (neg2 b70) b34 b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 h.g43.c7702 b6 b34 b41 b89
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b31 : v 31 := u7x0 (d13760 v h) b84 (neg2 b49) b90 (neg2 b42) (neg2 b57) (neg2 b70)
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b76 : v 76 := u4x1 (d11639 v h) (neg2 b57) b83 b43
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b66 : v 66 := u4x3 h.g20.c3598 b38 b40 b41
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  exact u4x4 h.g11.c1961 (neg2 b76) b20 b54 (neg2 b66)

theorem d13833 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 54 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : v 49 := u5x0 (d13827 v h) b34 (neg2 b77) (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u7x0 (d13830 v h) b54 b40 b43 (neg2 b49) b34 b41
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b29 : v 29 := u8x0 (d13829 v h) b83 b84 b89 b35 b5 b43 b34
  have b70 : ¬ v 70 := u7x0 (d13832 v h) b89 b54 b34 (neg2 b77) (neg2 b42) b41
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b76 : v 76 := u8x1 (d12715 v h) b35 b90 (neg2 b63) (neg2 b47) b55 b34 (neg2 b29)
  exact u5x5 h.g24.c4252 (neg2 b76) b48 b54 (neg2 b63) b68

theorem d13834 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u5x0 (d13827 v h) b34 (neg2 b77) (neg2 b42) b41
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b89 : v 89 := u6x0 (d13833 v h) b54 b34 (neg2 b77) (neg2 b42) b41
  have b70 : v 70 := u4x3 h.g22.c3949 (neg2 b89) b40 b41
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b48 : v 48 := u4x1 h.g45.c8055 (neg2 b70) b34 b41
  have b61 : v 61 := u5x3 h.g24.c4115 (neg2 b71) b43 b54 (neg2 b70)
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  exact u4x4 h.g42.c7595 b6 b34 b41 (neg2 b90)

theorem d13835 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 77 ∨ v 41 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u5x0 (d13827 v h) b34 (neg2 b77) (neg2 b42) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b54 : v 54 := u5x0 (d13834 v h) b34 (neg2 b77) (neg2 b42) b41
  have b91 : ¬ v 91 := u4x0 h.g19.c3510 b35 (neg2 b54) b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  exact u4x4 (d11617 v h) (neg2 b71) b68 b61 b5

theorem d13836 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u4x3 h.g22.c3949 (neg2 b89) b40 b41
  have b33 : v 33 := u4x1 h.g38.c7109 b5 b40 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b75 : ¬ v 75 := u4x1 h.g38.c7100 b5 b40 (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  have b57 : ¬ v 57 := u5x0 h.g39.c7199 b5 b76 b40 (neg2 b89)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b43 : v 43 := u4x1 h.g31.c5124 (neg2 b70) (neg2 b71) b84
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d13838 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 55 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b64 : ¬ v 64 := u4x0 (d11703 v h) (neg2 b71) b84 (neg2 b85)
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b51 : ¬ v 51 := u4x1 h.g8.c1105 b8 b13 b64
  have b65 : ¬ v 65 := u5x0 h.g30.c4988 b8 (neg2 b71) b84 (neg2 b85)
  have b44 : v 44 := u4x0 h.g23.c4040 b51 b48 (neg2 b70)
  have b37 : v 37 := u4x0 h.g19.c3562 (neg2 b55) b41 b65
  exact u3x3 (d13259 v h) (neg2 b44) (neg2 b37) (neg2 b43)

theorem d13839 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b84 : ¬ v 84 := u5x3 h.g47.c8284 (neg2 b54) b35 (neg2 b77) b89
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u5x2 h.g26.c4443 (neg2 b83) b48 (neg2 b63) b49
  have b14 : ¬ v 14 := u11x0 (d13838 v h) (neg2 b55) (neg2 b6) (neg2 b85) b48 (neg2 b70) (neg2 b43) (neg2 b71) b84 (neg2 b42) b41
  have b51 : ¬ v 51 := u4x2 h.g9.c1344 (neg2 b77) b14 b61
  have b58 : ¬ v 58 := u4x3 h.g10.c1716 (neg2 b91) b14 b56
  have b44 : v 44 := u4x0 h.g23.c4040 b51 b48 (neg2 b70)
  have b30 : v 30 := u4x0 h.g15.c3072 (neg2 b54) b58 b35
  exact u4x4 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30) (neg2 b44)

theorem d13840 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b29 : ¬ v 29 := u12x0 (d13839 v h) b48 (neg2 b70) (neg2 b43) (neg2 b71) b35 (neg2 b54) b40 b5 (neg2 b77) (neg2 b42) b41
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b90 : v 90 := u5x4 h.g39.c7198 (neg2 b57) b5 b76 b40
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  exact u4x4 h.g22.c3977 (neg2 b90) b41 b40 (neg2 b69)

theorem d13841 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 71 ∨ v 84 ∨ v 35 ∨ v 40 ∨ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b61 : ¬ v 61 := u5x3 h.g18.c3354 (neg2 b85) b29 b33 b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  exact u4x4 (d11617 v h) (neg2 b71) b68 b61 b5

theorem d13842 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 90 ∨ ¬ v 82 ∨ v 40 ∨ v 5 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u5x2 h.g39.c7198 (neg2 b57) b5 b40 b90
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  exact u4x4 h.g21.c3788 (neg2 b76) b41 b40 (neg2 b69)

theorem d13843 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b84 : ¬ v 84 := u5x3 h.g47.c8284 (neg2 b54) b35 (neg2 b77) b89
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b48 : ¬ v 48 := u8x0 (d13841 v h) (neg2 b43) (neg2 b71) b84 b35 b40 b5 (neg2 b34)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b70 : ¬ v 70 := u11x1 (d13840 v h) b48 (neg2 b43) (neg2 b71) b35 (neg2 b54) b40 b5 (neg2 b77) (neg2 b42) b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b57 : ¬ v 57 := u6x0 (d13842 v h) b90 (neg2 b82) b40 b5 b41
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d13844 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 90 ∨ ¬ v 82 ∨ v 35 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d13845 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 33 ∨ ¬ v 29 ∨ v 57 ∨ v 48 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  exact u7x7 (d13071 v h) b57 b22 b26 b15 b19 (neg2 b27) (neg2 b20)

theorem d13846 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b84 : ¬ v 84 := u5x3 h.g47.c8284 (neg2 b54) b35 (neg2 b77) b89
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b43 : ¬ v 43 := u9x0 (d13843 v h) (neg2 b71) b35 (neg2 b54) b40 b5 (neg2 b77) (neg2 b42) b41
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b70 : ¬ v 70 := u4x0 h.g31.c5124 b43 (neg2 b71) b84
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b57 : ¬ v 57 := u6x0 (d13842 v h) b90 (neg2 b82) b40 b5 b41
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  have b76 : ¬ v 76 := u7x0 (d13845 v h) (neg2 b33) (neg2 b29) b57 b48 (neg2 b34) b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b75 : ¬ v 75 := u4x0 h.g21.c3761 b40 b41 (neg2 b69)
  have b49 : ¬ v 49 := u7x6 (d10988 v h) (neg2 b69) b78 b41 b40 (neg2 b42) (neg2 b7)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b85 : v 85 := u4x3 h.g35.c6454 b4 b32 b78
  exact u6x6 (d13831 v h) (neg2 b71) b83 b84 (neg2 b85) b5 b43

theorem d13847 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 85 ∨ ¬ v 82 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b57 : ¬ v 57 := u4x0 (d11658 v h) b5 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b76 : ¬ v 76 := u7x0 (d13845 v h) (neg2 b33) (neg2 b29) b57 b48 (neg2 b34) b41
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b75 : ¬ v 75 := u4x0 h.g21.c3761 b40 b41 (neg2 b69)
  have b49 : ¬ v 49 := u7x6 (d10988 v h) (neg2 b69) b78 b41 b40 (neg2 b42) (neg2 b7)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  exact u4x4 h.g26.c4446 (neg2 b83) b48 b55 b49

theorem d13848 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 71 ∨ ¬ v 82 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b70 : v 70 := u10x0 (d13847 v h) (neg2 b85) (neg2 b82) b35 (neg2 b54) b40 b5 (neg2 b34) (neg2 b42) b41
  have b57 : ¬ v 57 := u6x0 (d13842 v h) b90 (neg2 b82) b40 b5 b41
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b76 : ¬ v 76 := u7x0 (d13845 v h) (neg2 b33) (neg2 b29) b57 b48 (neg2 b34) b41
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b37 : v 37 := u4x0 h.g19.c3572 b40 b41 (neg2 b69)
  have b75 : ¬ v 75 := u4x0 h.g21.c3761 b40 b41 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b78 : ¬ v 78 := u4x2 (d11720 v h) (neg2 b50) b75 b43
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  exact u6x6 (d13766 v h) (neg2 b37) b78 (neg2 b39) (neg2 b46) b71 (neg2 b42)

theorem d13849 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ v 56 ∨ v 43 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 89 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b83 : ¬ v 83 := u9x2 (d12902 v h) (neg2 b62) b75 b56 b40 b76 b48 b35 (neg2 b29)
  have b32 : ¬ v 32 := u7x0 (d13457 v h) b75 (neg2 b29) b89 (neg2 b34) (neg2 b50) (neg2 b6)
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b60 : v 60 := u4x2 h.g16.c3126 b32 (neg2 b54) b35
  have b88 : ¬ v 88 := u5x0 h.g18.c3423 b32 (neg2 b54) b63 b35
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b22 : v 22 := u5x1 h.g29.c4844 (neg2 b60) b76 b83 (neg2 b85)
  have b28 : v 28 := u4x0 h.g46.c8146 (neg2 b77) b81 b88
  exact u3x3 (d13257 v h) (neg2 b22) (neg2 b28) (neg2 b42)

theorem d13850 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 71 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d13851 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 62 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 85 ∨ v 71 ∨ v 89 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b84 : ¬ v 84 := u5x3 h.g47.c8284 (neg2 b54) b35 (neg2 b77) b89
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b76 : ¬ v 76 := u7x0 (d13845 v h) (neg2 b33) (neg2 b29) b57 b48 (neg2 b34) b41
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b75 : v 75 := u17x0 (d13849 v h) (neg2 b50) b56 b43 b76 b48 (neg2 b29) (neg2 b62) (neg2 b6) (neg2 b85) b89 b35 (neg2 b54) b40 (neg2 b34) (neg2 b77) (neg2 b42)
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b32 : ¬ v 32 := u6x0 (d13850 v h) (neg2 b33) (neg2 b29) (neg2 b6) b71 (neg2 b34)
  have b39 : v 39 := u4x2 h.g36.c6649 (neg2 b54) b32 b89
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b91 : v 91 := u4x3 h.g37.c7021 (neg2 b68) b32 b84
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b37 : ¬ v 37 := u6x0 (d13766 v h) b78 (neg2 b39) (neg2 b46) b71 (neg2 b42)
  have b44 : v 44 := u4x3 h.g32.c5553 (neg2 b62) b37 b76
  have b30 : v 30 := u4x1 h.g32.c5353 (neg2 b54) b37 b89
  exact u4x4 h.g3.c408 (neg2 b30) (neg2 b44) (neg2 b33) (neg2 b47)

theorem d13852 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 13 ∨ ¬ v 12 ∨ v 61 ∨ ¬ v 6 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b19 : ¬ v 19 := u4x1 h.g1.c145 (neg2 b12) (neg2 b13) (neg2 b20)
  exact u4x4 h.g11.c2001 (neg2 b77) b21 b19 b61

theorem d13853 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 62 ∨ v 57 ∨ ¬ v 90 ∨ ¬ v 70 ∨ ¬ v 85 ∨ v 71 ∨ v 89 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b6 : v 6 := u4x0 h.g42.c7577 b71 b41 (neg2 b90)
  have b33 : ¬ v 33 := u14x0 (d13851 v h) (neg2 b62) b57 (neg2 b6) (neg2 b70) (neg2 b85) b71 b89 b35 (neg2 b54) b40 (neg2 b77) (neg2 b42) b41
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b84 : ¬ v 84 := u5x3 h.g47.c8284 (neg2 b54) b35 (neg2 b77) b89
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b39 : v 39 := u4x2 h.g36.c6649 (neg2 b54) b32 b89
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b26 : v 26 := u4x1 h.g14.c2785 (neg2 b82) (neg2 b60) b69
  have b43 : ¬ v 43 := u3x2 (d13260 v h) (neg2 b46) (neg2 b39)
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b76 : ¬ v 76 := u4x1 h.g43.c7667 b27 b41 (neg2 b90)
  have b83 : v 83 := u5x3 h.g29.c4844 (neg2 b60) b22 b76 (neg2 b85)
  have b78 : ¬ v 78 := u5x3 h.g29.c4847 (neg2 b60) b22 b76 (neg2 b85)
  have b55 : v 55 := u5x2 h.g14.c2794 (neg2 b83) b27 (neg2 b60) b69
  have b37 : ¬ v 37 := u6x0 (d13766 v h) b78 (neg2 b39) (neg2 b46) b71 (neg2 b42)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  have b86 : ¬ v 86 := u4x3 h.g32.c5552 (neg2 b62) b37 b76
  have b65 : v 65 := u4x3 h.g19.c3559 b37 (neg2 b55) (neg2 b62)
  have b12 : v 12 := u4x0 h.g38.c7126 (neg2 b75) b40 b86
  have b13 : v 13 := u4x1 h.g10.c1691 (neg2 b90) b56 (neg2 b65)
  have b20 : ¬ v 20 := u6x0 (d13852 v h) (neg2 b13) (neg2 b12) b61 (neg2 b6) (neg2 b77)
  have b21 : v 21 := u4x3 h.g12.c2340 (neg2 b90) b20 b56
  have b19 : v 19 := u4x1 h.g11.c2140 (neg2 b82) b20 b69
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d13854 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 26 ∨ v 61 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b12 : ¬ v 12 := u4x0 h.g1.c166 (neg2 b26) (neg2 b13) (neg2 b27)
  exact u4x4 h.g9.c1299 (neg2 b75) b12 b61 b14

theorem d13855 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 13 ∨ ¬ v 55 ∨ ¬ v 83 ∨ v 56 ∨ v 48 ∨ v 69 ∨ ¬ v 90 ∨ v 89 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b14 : v 14 := u4x3 h.g10.c1692 (neg2 b90) b13 b56
  have b73 : v 73 := u4x1 h.g42.c7632 b20 b41 b48
  have b52 : ¬ v 52 := u4x2 h.g11.c2158 (neg2 b83) b20 b69
  have b66 : ¬ v 66 := u4x3 h.g12.c2339 (neg2 b90) b20 b56
  have b38 : v 38 := u4x1 h.g33.c6019 (neg2 b55) (neg2 b73) b89
  have b10 : v 10 := u4x0 h.g8.c1123 b52 b13 b66
  exact u4x4 h.g1.c204 (neg2 b10) (neg2 b38) (neg2 b14) (neg2 b42)

theorem d13856 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b89 : ¬ v 89 := u7x0 (d13836 v h) b35 (neg2 b54) b40 b5 (neg2 b34) b41
  have b82 : v 82 := u5x3 h.g47.c8281 (neg2 b54) b35 (neg2 b77) b89
  have b71 : ¬ v 71 := u8x0 (d13846 v h) b35 (neg2 b54) b40 b5 (neg2 b77) (neg2 b42) b41
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b70 : v 70 := u10x0 (d13847 v h) (neg2 b85) (neg2 b82) b35 (neg2 b54) b40 b5 (neg2 b34) (neg2 b42) b41
  have b90 : v 90 := u10x0 (d13848 v h) b71 (neg2 b82) b35 (neg2 b54) b40 b5 (neg2 b34) (neg2 b42) b41
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b6 : v 6 := u4x0 h.g42.c7577 b71 b41 (neg2 b90)
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b33 : ¬ v 33 := u14x0 (d13851 v h) (neg2 b62) b57 (neg2 b6) (neg2 b70) (neg2 b85) b71 b89 b35 (neg2 b54) b40 (neg2 b77) (neg2 b42) b41
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b32 : v 32 := u14x0 (d13853 v h) (neg2 b62) b57 (neg2 b90) (neg2 b70) (neg2 b85) b71 b89 b35 (neg2 b54) b40 (neg2 b77) (neg2 b42) b41
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b48 : ¬ v 48 := u6x5 (d13391 v h) b71 (neg2 b32) (neg2 b6) (neg2 b29) (neg2 b34)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b88 : ¬ v 88 := u4x3 h.g34.c6443 b4 b71 b39
  have b46 : v 46 := u4x3 h.g34.c6444 b4 b71 b39
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b43 : ¬ v 43 := u4x1 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b75 : v 75 := u17x0 (d13849 v h) (neg2 b50) b56 b43 b76 b48 (neg2 b29) (neg2 b62) (neg2 b6) (neg2 b85) b89 b35 (neg2 b54) b40 (neg2 b34) (neg2 b77) (neg2 b42)
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b91 : v 91 := u6x2 (d12898 v h) b33 (neg2 b75) (neg2 b82) b40 b35
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b55 : v 55 := u5x2 h.g26.c4441 (neg2 b83) b48 (neg2 b63) b69
  have b13 : ¬ v 13 := u6x0 (d13854 v h) (neg2 b27) (neg2 b75) (neg2 b26) b61 (neg2 b6)
  have b20 : v 20 := u11x0 (d13855 v h) b13 (neg2 b55) (neg2 b83) b56 b48 b69 (neg2 b90) b89 (neg2 b42) b41
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b19 : ¬ v 19 := u4x0 h.g2.c250 (neg2 b26) (neg2 b20) (neg2 b27)
  exact u4x4 h.g11.c2001 (neg2 b77) b21 b19 b61

theorem d13857 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 29 ∨ v 6 ∨ ¬ v 54 ∨ v 40 ∨ v 5 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b76 : ¬ v 76 := u4x1 h.g42.c7586 b6 b41 (neg2 b90)
  have b82 : ¬ v 82 := u4x0 h.g6.c841 b5 (neg2 b57) b69
  have b89 : ¬ v 89 := u5x4 h.g39.c7199 (neg2 b57) b5 b76 b40
  exact u4x4 h.g28.c4699 (neg2 b54) b29 b82 b89

theorem d13858 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b35 : v 35 := u7x0 (d13856 v h) (neg2 b54) b40 b5 (neg2 b77) (neg2 b42) b41
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b90 : ¬ v 90 := u7x0 (d13857 v h) b29 b6 (neg2 b54) b40 b5 b41
  have b82 : ¬ v 82 := u6x2 (d13842 v h) (neg2 b57) b90 b40 b5 b41
  have b76 : v 76 := u5x2 h.g39.c7198 (neg2 b57) b5 b40 b90
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  exact u4x4 h.g42.c7582 b6 (neg2 b76) (neg2 b83) b85

theorem d13860 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  exact u4x4 h.g25.c4284 (neg2 b77) b49 b54 b48

theorem d13861 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b33 : ¬ v 33 := u5x0 (d13860 v h) (neg2 b35) b54 (neg2 b34) (neg2 b77)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b78 : ¬ v 78 := u4x1 (d11535 v h) (neg2 b57) b29 (neg2 b85)
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b49 : v 49 := u5x1 h.g25.c4277 (neg2 b77) b54 b61 (neg2 b70)
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  exact u7x7 (d10988 v h) (neg2 b69) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)

theorem d13862 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 57 ∨ v 29 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7109 b5 b33 b40
  have b61 : ¬ v 61 := u5x3 h.g18.c3354 (neg2 b85) b29 b33 b35
  have b63 : v 63 := u5x3 h.g18.c3351 (neg2 b85) b29 b33 b35
  have b90 : v 90 := u5x4 h.g39.c7216 (neg2 b57) b5 b33 b40
  have b70 : v 70 := u4x3 (d11658 v h) (neg2 b57) b5 (neg2 b85)
  have b49 : v 49 := u5x1 h.g25.c4277 (neg2 b77) b54 b61 (neg2 b70)
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g6.c841 b5 (neg2 b57) b69
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  exact u4x4 (d11716 v h) b89 (neg2 b50) b82 b29

theorem d13863 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 29 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b33 : v 33 := u8x0 (d13862 v h) (neg2 b57) b29 b40 b5 (neg2 b77) (neg2 b42) b41
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b49 : v 49 := u4x1 h.g25.c4284 (neg2 b77) b54 b48
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c841 b5 (neg2 b57) b69
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b50 : ¬ v 50 := u4x1 (d11540 v h) b29 b82 b43
  have b64 : ¬ v 64 := u4x3 h.g5.c653 (neg2 b75) b5 (neg2 b57)
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d13864 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 64 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  exact u4x4 h.g8.c1114 b8 b12 b13 b64

theorem d13865 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 29 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b57 : ¬ v 57 := u7x0 (d13863 v h) b29 b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b49 : v 49 := u4x1 h.g25.c4284 (neg2 b77) b54 b48
  have b82 : v 82 := u7x1 (d13533 v h) b57 (neg2 b49) (neg2 b77) b41 b29 b35
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b14 : ¬ v 14 := u5x0 (d13864 v h) b64 (neg2 b6) (neg2 b49) (neg2 b42)
  have b61 : v 61 := u4x3 h.g9.c1335 (neg2 b77) b14 b54
  have b85 : ¬ v 85 := u5x0 h.g17.c3336 b29 b56 (neg2 b61) b35
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b89 : ¬ v 89 := u5x1 (d13117 v h) (neg2 b62) b40 b48 (neg2 b83)
  exact u4x4 h.g44.c7819 (neg2 b55) b41 b75 b89

theorem d13866 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 84 ∨ ¬ v 64 ∨ ¬ v 82 ∨ v 35 ∨ v 5 ∨ ¬ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  have b55 : v 55 := u4x2 h.g17.c3309 (neg2 b84) b35 (neg2 b61)
  have b91 : ¬ v 91 := u5x4 h.g48.c8474 (neg2 b61) b35 (neg2 b77) (neg2 b84)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  exact u5x5 h.g40.c7393 (neg2 b64) b5 (neg2 b75) (neg2 b82) b91

theorem d13867 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b57 : ¬ v 57 := u7x0 (d13863 v h) b29 b40 b5 (neg2 b77) (neg2 b42) b41
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b49 : v 49 := u4x1 h.g25.c4284 (neg2 b77) b54 b48
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b82 : v 82 := u7x1 (d13533 v h) b57 (neg2 b49) (neg2 b77) b41 b29 b35
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b64 : v 64 := u7x0 (d13865 v h) b29 b40 b5 (neg2 b77) (neg2 b42) b41
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b61 : ¬ v 61 := u8x0 (d13866 v h) (neg2 b84) (neg2 b64) (neg2 b82) b35 b5 (neg2 b77) b41
  have b14 : v 14 := u4x1 h.g9.c1335 (neg2 b77) b54 b61
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  exact u4x4 h.g9.c1492 (neg2 b82) b12 b13 b69

theorem d13868 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 64 ∨ ¬ v 49 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u4x2 (d12143 v h) (neg2 b64) b5 b40
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b71 : ¬ v 71 := u4x0 (d11610 v h) (neg2 b64) b54 b61
  have b75 : ¬ v 75 := u4x0 h.g5.c650 b5 b61 (neg2 b64)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b53 : ¬ v 53 := u5x0 h.g43.c7765 b27 b75 b41 b89
  have b67 : ¬ v 67 := u4x3 h.g12.c2411 b22 b26 b27
  have b18 : v 18 := u4x0 h.g10.c1798 b53 b20 b67
  have b39 : v 39 := u4x0 h.g20.c3625 b40 b41 b67
  exact u4x4 h.g2.c291 (neg2 b18) (neg2 b39) (neg2 b21) (neg2 b42)

theorem d13869 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 61 ∨ ¬ v 64 ∨ ¬ v 49 ∨ ¬ v 29 ∨ v 35 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : v 33 := u6x0 (d12026 v h) (neg2 b61) (neg2 b64) b5 b40 b35
  have b6 : v 6 := u4x2 (d12143 v h) (neg2 b64) b5 b40
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b71 : ¬ v 71 := u4x1 (d11699 v h) (neg2 b64) b84 b43
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b57 : ¬ v 57 := u4x1 (d11739 v h) (neg2 b64) (neg2 b85) b5
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b76 : ¬ v 76 := u7x0 (d13845 v h) (neg2 b33) (neg2 b29) b57 b48 (neg2 b34) b41
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b69 : v 69 := u4x3 h.g26.c4444 (neg2 b83) b48 b55
  exact u7x7 (d10988 v h) (neg2 b69) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)

theorem d13870 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 49 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : v 29 := u6x0 (d13867 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : v 6 := u4x2 (d12143 v h) (neg2 b64) b5 b40
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b61 : v 61 := u8x0 (d13868 v h) (neg2 b64) (neg2 b49) b40 b5 (neg2 b77) (neg2 b42) b41
  have b55 : v 55 := u11x0 (d13869 v h) (neg2 b61) (neg2 b64) (neg2 b49) (neg2 b29) b35 b40 b5 (neg2 b34) (neg2 b42) b41
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b85 : v 85 := u4x3 h.g38.c7099 b5 (neg2 b75) b40
  have b69 : ¬ v 69 := u5x4 h.g21.c3743 (neg2 b75) b40 b54 b41
  have b91 : v 91 := u5x4 h.g40.c7396 (neg2 b64) b5 (neg2 b75) b40
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b56 : v 56 := u4x2 h.g19.c3498 (neg2 b91) b35 (neg2 b61)
  have b83 : v 83 := u4x2 h.g48.c8480 (neg2 b61) b35 (neg2 b91)
  exact u5x5 h.g26.c4450 (neg2 b83) b48 (neg2 b56) (neg2 b63) b69

theorem d13872 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 33 ∨ v 56 ∨ ¬ v 85 ∨ ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c172 (neg2 b29) (neg2 b12) (neg2 b33)
  have b13 : ¬ v 13 := u4x2 h.g1.c187 (neg2 b12) (neg2 b33) (neg2 b34)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  exact u5x5 h.g9.c1557 (neg2 b85) b8 b56 b13 b14

theorem d13873 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 85 ∨ ¬ v 68 ∨ ¬ v 75 ∨ ¬ v 61 ∨ ¬ v 49 ∨ ¬ v 29 ∨ v 35 ∨ v 40 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3498 b35 b56 (neg2 b61)
  have b33 : v 33 := u4x1 h.g41.c7513 (neg2 b68) b40 b91
  have b12 : ¬ v 12 := u7x0 (d13872 v h) (neg2 b33) b56 (neg2 b85) (neg2 b49) (neg2 b29) (neg2 b34)
  have b86 : v 86 := u4x3 h.g38.c7126 b12 (neg2 b75) b40
  have b65 : ¬ v 65 := u5x0 h.g41.c7423 b12 (neg2 b75) b40 b91
  have b30 : v 30 := u5x1 h.g18.c3363 (neg2 b86) b56 (neg2 b61) b35
  have b37 : v 37 := u4x0 h.g19.c3571 b40 b41 b65
  exact u3x3 (d13249 v h) (neg2 b30) (neg2 b37) (neg2 b29)

theorem d13874 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 61 ∨ v 64 ∨ v 43 ∨ ¬ v 49 ∨ ¬ v 29 ∨ v 35 ∨ v 54 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b68 : v 68 := u5x4 h.g20.c3742 (neg2 b75) b40 b54 b41
  have b85 : v 85 := u4x3 h.g38.c7099 b5 (neg2 b75) b40
  have b56 : v 56 := u11x0 (d13873 v h) (neg2 b85) (neg2 b68) (neg2 b75) (neg2 b61) (neg2 b49) (neg2 b29) b35 b40 (neg2 b34) b41
  have b48 : v 48 := u4x2 h.g23.c4021 b43 (neg2 b56) b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4018 b43 (neg2 b56) b64
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  exact u5x5 h.g41.c7504 (neg2 b68) b33 (neg2 b75) b40 b91

theorem d13875 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 61 ∨ v 43 ∨ ¬ v 49 ∨ v 35 ∨ v 40 ∨ v 5 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b84 : ¬ v 84 := u4x0 h.g17.c3327 b35 b33 (neg2 b61)
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  exact u5x5 h.g31.c5123 (neg2 b70) b43 (neg2 b71) b84 (neg2 b85)

theorem d13876 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 49 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b64 : ¬ v 64 := u7x0 (d13870 v h) (neg2 b49) b40 b5 (neg2 b77) (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b29 : v 29 := u6x0 (d13867 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b75 : ¬ v 75 := u12x0 (d13874 v h) (neg2 b61) b64 b43 (neg2 b49) (neg2 b29) b35 b54 b40 b5 (neg2 b34) b41
  have b48 : ¬ v 48 := u9x0 (d13875 v h) (neg2 b61) b43 (neg2 b49) b35 b40 b5 (neg2 b34) b41
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b82 : v 82 := u4x3 (d11721 v h) b75 (neg2 b50) b43
  have b78 : ¬ v 78 := u4x2 (d11720 v h) (neg2 b50) b75 b43
  have b6 : v 6 := u5x1 h.g43.c7686 (neg2 b50) b75 b41 b48
  have b33 : v 33 := u4x1 h.g17.c3273 (neg2 b82) (neg2 b61) b35
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b14 : ¬ v 14 := u5x0 (d13864 v h) b64 (neg2 b6) (neg2 b49) (neg2 b42)
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b13 : v 13 := u4x3 h.g9.c1341 (neg2 b77) b14 b54
  have b8 : ¬ v 8 := u4x0 h.g1.c173 (neg2 b29) (neg2 b13) (neg2 b34)
  have b12 : ¬ v 12 := u4x0 h.g1.c187 (neg2 b33) (neg2 b13) (neg2 b34)
  exact u4x4 h.g8.c1108 b8 b12 b57 b64

theorem d13877 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b64 : ¬ v 64 := u7x0 (d13870 v h) (neg2 b49) b40 b5 (neg2 b77) (neg2 b42) b41
  have b61 : ¬ v 61 := u7x0 (d13876 v h) (neg2 b49) b40 b5 (neg2 b77) (neg2 b42) b41
  have b14 : v 14 := u4x1 h.g9.c1335 (neg2 b77) b54 b61
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b13 : v 13 := u4x2 h.g8.c1114 b8 b12 b64
  have b27 : v 27 := u4x2 h.g12.c2410 b22 b26 b64
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d13878 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b54 : ¬ v 54 := u6x0 (d13858 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b35 : ¬ v 35 := u6x0 (d13861 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b29 : v 29 := u6x0 (d13867 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b49 : ¬ v 49 := u6x0 (d13877 v h) b40 b5 (neg2 b77) (neg2 b42) b41
  have b48 : v 48 := u4x3 h.g25.c4284 (neg2 b77) b49 b54
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g48.c8484 (neg2 b61) b35 b49
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b32 : v 32 := u4x0 h.g16.c3138 b33 (neg2 b61) b35
  have b6 : v 6 := u4x0 h.g42.c7577 b71 b41 (neg2 b90)
  exact u6x6 (d13391 v h) b71 (neg2 b32) (neg2 b6) (neg2 b29) (neg2 b34) (neg2 b48)

theorem d13879 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 61 ∨ ¬ v 54 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b29 : v 29 := u4x0 h.g15.c3048 (neg2 b54) (neg2 b61) b35
  have b33 : v 33 := u4x1 h.g17.c3273 (neg2 b82) (neg2 b61) b35
  exact u3x3 (d13237 v h) (neg2 b33) (neg2 b40) (neg2 b29)

theorem d13880 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b35 : v 35 := u6x0 (d13879 v h) (neg2 b61) (neg2 b54) b49 (neg2 b40) (neg2 b77)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  exact u4x4 h.g15.c3046 b29 (neg2 b54) (neg2 b61) b64

theorem d13881 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 54 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b56 : ¬ v 56 := u5x1 (d12881 v h) (neg2 b47) (neg2 b40) b48 (neg2 b42)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b90 : v 90 := u5x4 h.g39.c7213 (neg2 b57) b5 b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  exact u4x4 h.g22.c3959 (neg2 b90) b41 b56 (neg2 b69)

theorem d13882 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 43 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b70 : ¬ v 70 := u4x0 h.g31.c5133 b43 b29 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  exact u5x5 (d10391 v h) (neg2 b57) b68 b78 b5 b70

theorem d13884 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 84 ∨ ¬ v 82 ∨ v 61 ∨ ¬ v 54 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : ¬ v 35 := u7x0 (d13881 v h) (neg2 b54) (neg2 b40) b5 (neg2 b34) (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b29 : v 29 := u6x0 (d13882 v h) b84 b35 (neg2 b54) b43 b5
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b56 : ¬ v 56 := u5x1 (d12881 v h) (neg2 b47) (neg2 b40) b48 (neg2 b42)
  have b70 : v 70 := u5x4 h.g22.c3955 (neg2 b90) b41 b56 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g22.c3959 (neg2 b90) b41 b56
  have b32 : v 32 := u7x0 (d11358 v h) b89 b84 (neg2 b54) (neg2 b47) (neg2 b40) (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b6 : v 6 := u14x0 (d11357 v h) b56 (neg2 b62) b84 (neg2 b82) b5 (neg2 b29) b43 b33 (neg2 b47) (neg2 b85) b41 (neg2 b40) (neg2 b70)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b75 : v 75 := u7x1 (d13457 v h) (neg2 b32) (neg2 b29) b89 (neg2 b34) (neg2 b50) (neg2 b6)
  have b88 : ¬ v 88 := u4x3 h.g34.c6443 b4 b71 b39
  have b74 : ¬ v 74 := u5x2 h.g35.c6532 (neg2 b50) b4 b39 b89
  have b26 : v 26 := u4x0 h.g39.c7186 b33 (neg2 b82) b88
  have b27 : v 27 := u4x0 h.g43.c7659 b74 b41 b48
  have b13 : ¬ v 13 := u6x0 (d13854 v h) (neg2 b27) (neg2 b75) (neg2 b26) b61 (neg2 b6)
  have b14 : v 14 := u4x3 h.g10.c1692 (neg2 b90) b13 b56
  have b12 : v 12 := u4x1 h.g9.c1492 (neg2 b82) b13 b69
  exact u4x4 h.g1.c209 (neg2 b12) (neg2 b40) (neg2 b14) (neg2 b42)

theorem d13885 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 90 ∨ ¬ v 62 ∨ v 89 ∨ ¬ v 29 ∨ v 84 ∨ ¬ v 54 ∨ v 48 ∨ ¬ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b32 : v 32 := u7x0 (d11358 v h) b89 b84 (neg2 b54) (neg2 b47) (neg2 b40) (neg2 b70)
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  exact u4x4 h.g37.c6847 (neg2 b62) b39 b76 b90

theorem d13886 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b40 : v 40 := u5x0 (d13878 v h) b5 (neg2 b77) (neg2 b42) b41
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b61 : ¬ v 61 := u6x0 (d13880 v h) (neg2 b40) b5 (neg2 b34) (neg2 b77) (neg2 b42)
  have b35 : ¬ v 35 := u7x0 (d13881 v h) (neg2 b54) (neg2 b40) b5 (neg2 b34) (neg2 b42) b41
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b29 : v 29 := u6x0 (d13882 v h) b84 b35 (neg2 b54) b43 b5
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b90 : ¬ v 90 := u10x0 (d13884 v h) b84 (neg2 b82) b61 (neg2 b54) (neg2 b40) b5 (neg2 b34) (neg2 b42) b41
  have b70 : ¬ v 70 := u10x0 (d13885 v h) b90 (neg2 b62) b89 (neg2 b29) b84 (neg2 b54) b48 (neg2 b40) b41
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g44.c7830 (neg2 b55) b41 b48
  have b68 : v 68 := u5x4 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b32 : v 32 := u7x0 (d10543 v h) (neg2 b40) (neg2 b68) (neg2 b62) b90 (neg2 b47) b84
  exact u3x3 (d13230 v h) (neg2 b32) (neg2 b39) (neg2 b29)

theorem d13888 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 89 ∨ v 69 ∨ v 33 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 5 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b26 : v 26 := u4x1 h.g14.c2785 (neg2 b82) (neg2 b60) b69
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d13889 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 29 ∨ v 48 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b90 : v 90 := u5x1 (d13844 v h) b33 (neg2 b82) b35 b40
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b76 : ¬ v 76 := u5x2 h.g45.c8045 (neg2 b70) b48 b41 (neg2 b90)
  have b89 : ¬ v 89 := u5x4 h.g40.c7349 (neg2 b62) b40 b33 (neg2 b82)
  have b32 : v 32 := u8x0 (d13888 v h) b89 b69 b33 b35 (neg2 b54) (neg2 b5) (neg2 b77)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b46 : v 46 := u4x3 h.g37.c6849 (neg2 b62) b39 b76
  have b88 : ¬ v 88 := u4x3 h.g37.c6848 (neg2 b62) b39 b76
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b43 : ¬ v 43 := u4x1 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b6 : ¬ v 6 := u4x2 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d13890 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 48 ∨ v 35 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b33 : v 33 := u9x0 (d13889 v h) (neg2 b29) b48 b35 (neg2 b54) b40 (neg2 b5) (neg2 b77) b41
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b70 : ¬ v 70 := u4x0 h.g31.c5124 b43 (neg2 b71) b84
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b69 : ¬ v 69 := u4x3 h.g21.c3761 (neg2 b75) b40 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b83 : ¬ v 83 := u4x0 h.g7.c862 b6 (neg2 b50) b69
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b57 : ¬ v 57 := u4x1 (d11632 v h) b83 (neg2 b71) b43
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b53 : ¬ v 53 := u4x1 h.g12.c2397 b22 b57 b28
  have b18 : v 18 := u4x0 h.g10.c1800 b53 b20 b21
  have b46 : v 46 := u4x0 h.g23.c4095 b53 b48 b49
  exact u4x4 h.g2.c310 (neg2 b18) (neg2 b46) (neg2 b19) (neg2 b47)

theorem d13891 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 61 ∨ v 29 ∨ v 48 ∨ v 84 ∨ ¬ v 82 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b55 : v 55 := u5x2 h.g26.c4440 (neg2 b83) b48 b62 b49
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b69 : ¬ v 69 := u5x4 h.g21.c3746 (neg2 b75) b40 (neg2 b55) b61
  have b43 : v 43 := u4x3 h.g31.c5079 (neg2 b68) b29 b84
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d13892 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 90 ∨ ¬ v 33 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d13893 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  exact u4x4 h.g15.c3015 (neg2 b91) b28 b56 b27

theorem d13894 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 48 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b29 : ¬ v 29 := u9x0 (d13890 v h) b48 b35 (neg2 b54) b40 (neg2 b5) (neg2 b34) (neg2 b77) b41
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b90 : v 90 := u12x0 (d13891 v h) (neg2 b33) (neg2 b57) b61 b29 b48 b84 (neg2 b82) b40 (neg2 b5) (neg2 b34) b41
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b19 : ¬ v 19 := u6x0 (d13892 v h) (neg2 b90) (neg2 b33) b56 (neg2 b5) (neg2 b34)
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  have b59 : ¬ v 59 := u4x2 h.g11.c2137 (neg2 b82) b19 b69
  have b20 : v 20 := u4x2 h.g11.c2140 (neg2 b82) b19 b69
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b31 : v 31 := u4x0 h.g15.c3099 (neg2 b54) b59 b35
  have b68 : v 68 := u5x4 h.g10.c1837 (neg2 b71) b15 b19 b61
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b83 : v 83 := u5x3 h.g33.c6060 (neg2 b57) b3 b76 b45
  have b26 : ¬ v 26 := u6x0 (d13893 v h) (neg2 b91) (neg2 b33) b56 (neg2 b5) (neg2 b34)
  have b28 : v 28 := u4x1 h.g13.c2649 (neg2 b77) b26 b61
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d13895 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 91 ∨ v 56 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b13 : ¬ v 13 := u4x2 h.g1.c145 (neg2 b12) (neg2 b19) (neg2 b20)
  exact u4x4 h.g10.c1719 (neg2 b91) b14 b56 b13

theorem d13896 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 39 ∨ v 67 ∨ v 60 ∨ ¬ v 75 ∨ v 61 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u4x3 h.g9.c1299 (neg2 b75) b12 b61
  have b11 : v 11 := u4x0 h.g9.c1162 b12 b60 b67
  exact u4x4 h.g1.c207 (neg2 b11) (neg2 b39) (neg2 b14) (neg2 b42)

theorem d13897 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 12 ∨ v 60 ∨ ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 91 ∨ ¬ v 32 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u4x0 h.g2.c269 (neg2 b32) (neg2 b20) (neg2 b34)
  have b21 : ¬ v 21 := u4x2 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b28)
  have b19 : ¬ v 19 := u6x1 (d13895 v h) (neg2 b12) (neg2 b20) (neg2 b91) b56 (neg2 b5)
  exact u4x4 h.g10.c1812 b18 b19 b60 b21

theorem d13898 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 75 ∨ ¬ v 83 ∨ ¬ v 91 ∨ ¬ v 32 ∨ v 76 ∨ v 69 ∨ ¬ v 62 ∨ ¬ v 90 ∨ v 33 ∨ v 61 ∨ v 56 ∨ ¬ v 82 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b28 : v 28 := u4x1 h.g13.c2649 (neg2 b77) b26 b61
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  have b60 : ¬ v 60 := u4x2 h.g14.c2785 (neg2 b82) b26 b69
  have b88 : v 88 := u4x3 h.g39.c7189 b26 b33 b40
  have b67 : ¬ v 67 := u4x3 h.g13.c2594 (neg2 b75) b26 b61
  have b6 : ¬ v 6 := u4x0 h.g0.c63 (neg2 b27) (neg2 b7) (neg2 b28)
  have b39 : v 39 := u4x1 h.g37.c6848 (neg2 b62) b76 (neg2 b88)
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b12 : v 12 := u7x0 (d13896 v h) (neg2 b39) b67 b60 (neg2 b75) b61 (neg2 b42)
  have b20 : ¬ v 20 := u10x0 (d13897 v h) (neg2 b12) b60 (neg2 b27) (neg2 b28) (neg2 b91) (neg2 b32) b56 (neg2 b5) (neg2 b34)
  have b21 : v 21 := u4x3 h.g12.c2340 (neg2 b90) b20 b56
  have b15 : v 15 := u4x0 h.g10.c1744 b50 b20 b64
  exact u3x3 (d13234 v h) (neg2 b15) (neg2 b21) (neg2 b42)

theorem d13899 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 91 ∨ v 56 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : v 27 := u4x3 h.g15.c3015 (neg2 b91) b28 b56
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b13 : ¬ v 13 := u4x2 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b27)
  exact u4x4 h.g10.c1719 (neg2 b91) b14 b56 b13

theorem d13900 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 83 ∨ ¬ v 42 ∨ ¬ v 91 ∨ ¬ v 32 ∨ v 76 ∨ v 69 ∨ ¬ v 62 ∨ ¬ v 90 ∨ v 33 ∨ v 61 ∨ v 56 ∨ ¬ v 82 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b26 : v 26 := u17x0 (d13898 v h) (neg2 b75) (neg2 b83) (neg2 b91) (neg2 b32) b76 b69 (neg2 b62) (neg2 b90) b33 b61 b56 (neg2 b82) (neg2 b5) (neg2 b34) (neg2 b77) (neg2 b42)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : v 27 := u4x3 h.g15.c3015 (neg2 b91) b28 b56
  have b19 : ¬ v 19 := u7x0 (d12105 v h) (neg2 b26) (neg2 b27) b56 (neg2 b5) (neg2 b90) (neg2 b7)
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  have b20 : v 20 := u4x2 h.g11.c2140 (neg2 b82) b19 b69
  have b12 : ¬ v 12 := u5x0 (d13899 v h) (neg2 b26) (neg2 b91) b56 (neg2 b5)
  have b14 : v 14 := u4x3 h.g9.c1299 (neg2 b75) b12 b61
  have b13 : v 13 := u4x2 h.g9.c1492 (neg2 b82) b12 b69
  exact u4x4 h.g1.c147 (neg2 b13) (neg2 b20) (neg2 b14) (neg2 b21)

theorem d13901 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 32 ∨ v 33 ∨ v 61 ∨ v 29 ∨ v 48 ∨ v 84 ∨ ¬ v 82 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : v 90 := u5x1 (d13844 v h) b33 (neg2 b82) b35 b40
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b76 : ¬ v 76 := u5x2 h.g45.c8045 (neg2 b70) b48 b41 (neg2 b90)
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b55 : v 55 := u5x2 h.g26.c4442 (neg2 b83) b48 (neg2 b63) (neg2 b70)
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  exact u16x16 (d13900 v h) (neg2 b75) (neg2 b83) (neg2 b42) (neg2 b91) (neg2 b32) b76 b69 (neg2 b62) (neg2 b90) b33 b61 b56 (neg2 b82) (neg2 b5) (neg2 b34) (neg2 b77)

theorem d13902 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 68 ∨ v 69 ∨ v 61 ∨ v 48 ∨ ¬ v 82 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b14 : v 14 := u4x1 h.g9.c1353 (neg2 b77) b12 b61
  have b13 : v 13 := u4x2 h.g9.c1492 (neg2 b82) b12 b69
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c21 (neg2 b13) (neg2 b7) (neg2 b14)
  have b71 : ¬ v 71 := u5x0 h.g9.c1189 b8 b12 b61 b68
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d13903 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b29 : ¬ v 29 := u9x0 (d13890 v h) b48 b35 (neg2 b54) b40 (neg2 b5) (neg2 b34) (neg2 b77) b41
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b33 : ¬ v 33 := u7x0 (d13894 v h) b48 b35 (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b90 : v 90 := u5x1 (d13844 v h) b33 (neg2 b82) b35 b40
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b89 : ¬ v 89 := u5x4 h.g40.c7349 (neg2 b62) b40 b33 (neg2 b82)
  have b43 : v 43 := u4x1 h.g31.c5133 (neg2 b70) b29 b84
  have b32 : v 32 := u8x0 (d13888 v h) b89 b69 b33 b35 (neg2 b54) (neg2 b5) (neg2 b77)
  have b68 : ¬ v 68 := u12x0 (d13901 v h) (neg2 b32) b33 b61 b29 b48 b84 (neg2 b82) b35 (neg2 b77) (neg2 b42) b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b12 : v 12 := u9x0 (d13902 v h) b68 b69 b61 b48 (neg2 b82) (neg2 b77) (neg2 b42) b41
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  have b79 : v 79 := u4x2 h.g46.c8103 b14 b35 b49
  have b65 : ¬ v 65 := u5x0 h.g30.c4996 b8 b29 b84 b91
  have b44 : v 44 := u5x1 h.g25.c4336 (neg2 b79) b55 b48 b69
  have b37 : v 37 := u4x0 h.g19.c3571 b40 b41 b65
  exact u3x3 (d13259 v h) (neg2 b44) (neg2 b37) (neg2 b43)

theorem d13904 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b48 : v 48 := u6x0 (d13903 v h) b35 (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b90 : v 90 := u5x1 (d13844 v h) b33 (neg2 b82) b35 b40
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b56 : ¬ v 56 := u4x2 h.g25.c4287 (neg2 b77) b49 b61
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b76 : ¬ v 76 := u4x1 h.g42.c7586 b6 b41 (neg2 b90)
  have b89 : ¬ v 89 := u5x4 h.g40.c7349 (neg2 b62) b40 b33 (neg2 b82)
  have b43 : v 43 := u4x1 h.g31.c5124 (neg2 b70) (neg2 b71) b84
  have b32 : v 32 := u8x0 (d13888 v h) b89 b69 b33 b35 (neg2 b54) (neg2 b5) (neg2 b77)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b39 : v 39 := u4x1 h.g37.c6849 (neg2 b62) b76 b46
  have b27 : v 27 := u4x0 h.g43.c7658 b74 b41 (neg2 b90)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b83 : v 83 := u5x3 h.g36.c6708 (neg2 b57) b4 b76 b46
  have b68 : v 68 := u5x4 h.g12.c2485 (neg2 b71) b22 b26 b61
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  exact u16x16 (d13900 v h) (neg2 b75) (neg2 b83) (neg2 b42) (neg2 b91) (neg2 b32) b76 b69 (neg2 b62) (neg2 b90) b33 b61 b56 (neg2 b82) (neg2 b5) (neg2 b34) (neg2 b77)

theorem d13905 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 76 ∨ ¬ v 62 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  exact u4x4 h.g37.c6849 (neg2 b62) b39 b76 b46

theorem d13906 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 82 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b89 : ¬ v 89 := u5x4 h.g40.c7349 (neg2 b62) b40 b33 (neg2 b82)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b76 : ¬ v 76 := u4x1 h.g42.c7586 b6 b41 (neg2 b90)
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b32 : ¬ v 32 := u7x0 (d13905 v h) b76 (neg2 b62) (neg2 b48) (neg2 b35) (neg2 b34) (neg2 b42)
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b39 : v 39 := u4x2 h.g36.c6649 (neg2 b54) b32 b89
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b85 : v 85 := u6x1 (d10414 v h) (neg2 b39) b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  exact u4x4 h.g27.c4556 b22 (neg2 b71) b81 (neg2 b85)

theorem d13907 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b62 : ¬ v 62 := u7x0 (d13906 v h) (neg2 b82) (neg2 b48) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b68 : ¬ v 68 := u5x4 h.g17.c3260 (neg2 b82) b33 (neg2 b54) b62
  have b69 : v 69 := u4x3 h.g17.c3268 (neg2 b82) b33 b62
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b78 : ¬ v 78 := u5x3 h.g28.c4684 (neg2 b54) b29 b75 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b84 : ¬ v 84 := u5x0 h.g26.c4466 b49 b55 b62 (neg2 b70)
  have b46 : v 46 := u4x3 h.g35.c6456 b4 b32 b78
  have b43 : v 43 := u4x1 h.g31.c5133 (neg2 b70) b29 b84
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13908 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b82 : ¬ v 82 := u6x0 (d13907 v h) (neg2 b48) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b43 : v 43 := u4x3 h.g28.c4701 (neg2 b54) b29 b82
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b50 : v 50 := u11x10 (d13154 v h) (neg2 b89) (neg2 b43) b41 (neg2 b54) b33 (neg2 b47) (neg2 b35) b61 b40 (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u4x4 (d11683 v h) (neg2 b71) b68 (neg2 b50) b6

theorem d13909 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 71 ∨ v 33 ∨ v 29 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u4x3 h.g28.c4701 (neg2 b54) b29 b82
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b50 : ¬ v 50 := u4x3 (d11616 v h) (neg2 b71) b68 b61
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b20 : v 20 := u4x2 h.g10.c1746 b15 b50 b21
  have b27 : v 27 := u4x2 h.g12.c2394 b22 b50 b28
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20) (neg2 b27)

theorem d13910 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u4x3 h.g22.c3950 (neg2 b89) b40 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  exact u5x5 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62 b69

theorem d13911 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b48 : ¬ v 48 := u5x0 (d13908 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b82 : v 82 := u7x0 (d13909 v h) (neg2 b71) b33 b29 (neg2 b54) b40 (neg2 b5)
  have b61 : ¬ v 61 := u5x3 h.g17.c3262 (neg2 b82) b33 (neg2 b54) b69
  have b89 : ¬ v 89 := u6x0 (d13910 v h) (neg2 b82) b33 (neg2 b54) b40 b41
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b12 : v 12 := u9x0 (d13902 v h) b68 b69 b61 b48 (neg2 b82) (neg2 b77) (neg2 b42) b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b79 : v 79 := u4x2 h.g46.c8094 b14 (neg2 b77) b49
  have b44 : v 44 := u5x1 h.g25.c4336 (neg2 b79) b55 b48 b69
  have b2 : v 2 := u5x1 h.g6.c745 (neg2 b79) b55 b6 b69
  exact u4x4 h.g1.c114 (neg2 b2) (neg2 b44) (neg2 b5) (neg2 b47)

theorem d13912 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 69 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b68 : v 68 := u6x0 (d13911 v h) b69 (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b48 : ¬ v 48 := u5x0 (d13908 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b82 : v 82 := u7x0 (d13909 v h) (neg2 b71) b33 b29 (neg2 b54) b40 (neg2 b5)
  have b62 : v 62 := u5x3 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b69
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b89 : ¬ v 89 := u6x0 (d13910 v h) (neg2 b82) b33 (neg2 b54) b40 b41
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b85 : ¬ v 85 := u4x3 (d11642 v h) (neg2 b57) b76 b83
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b28 : v 28 := u4x1 h.g15.c3009 (neg2 b91) b56 b63
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  exact u4x4 h.g15.c2987 (neg2 b90) b27 b56 (neg2 b67)

theorem d13913 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b48 : ¬ v 48 := u5x0 (d13908 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b82 : v 82 := u7x0 (d13909 v h) (neg2 b71) b33 b29 (neg2 b54) b40 (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d13910 v h) (neg2 b82) b33 (neg2 b54) b40 b41
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b61 : ¬ v 61 := u5x3 h.g17.c3262 (neg2 b82) b33 (neg2 b54) b69
  have b62 : v 62 := u5x3 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b69
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b68 : v 68 := u6x0 (d13911 v h) b69 (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b83 : v 83 := u6x0 (d13912 v h) b69 (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b32 : ¬ v 32 := u16x4 (d13900 v h) (neg2 b75) (neg2 b83) (neg2 b42) (neg2 b91) b76 b69 (neg2 b62) (neg2 b90) b33 b61 b56 (neg2 b82) (neg2 b5) (neg2 b34) (neg2 b77)
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b60 : v 60 := u4x2 h.g16.c3125 b32 (neg2 b54) (neg2 b68)
  have b28 : v 28 := u4x0 h.g46.c8148 (neg2 b77) b81 b49
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  exact u3x3 (d13257 v h) (neg2 b22) (neg2 b28) (neg2 b42)

theorem d13914 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b35 : v 35 := u5x0 (d13904 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b48 : ¬ v 48 := u5x0 (d13908 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b82 : v 82 := u7x0 (d13909 v h) (neg2 b71) b33 b29 (neg2 b54) b40 (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d13910 v h) (neg2 b82) b33 (neg2 b54) b40 b41
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b69 : v 69 := u5x0 (d13913 v h) (neg2 b54) (neg2 b77) (neg2 b42) b41
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b75 : ¬ v 75 := u4x0 h.g21.c3761 b40 b41 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b85 : v 85 := u6x1 (d10414 v h) (neg2 b39) b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g43.c7686 b6 b75 b41 b48
  have b46 : v 46 := u4x3 h.g35.c6456 b4 b32 b78
  have b70 : v 70 := u4x2 (d11566 v h) b56 b6 (neg2 b85)
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13915 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u4x0 (d13835 v h) (neg2 b77) b41 (neg2 b42)
  have b5 : v 5 := u4x0 (d13886 v h) (neg2 b77) (neg2 b42) b41
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b54 : ¬ v 54 := u4x0 (d13914 v h) (neg2 b77) (neg2 b42) b41
  have b48 : v 48 := u4x3 h.g25.c4284 (neg2 b77) b49 b54
  have b63 : ¬ v 63 := u4x3 h.g25.c4281 (neg2 b77) b49 b54
  have b26 : ¬ v 26 := u5x0 (d13823 v h) (neg2 b5) b54 (neg2 b48) (neg2 b77)
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g39.c7190 b26 b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b56 : ¬ v 56 := u5x0 h.g47.c8335 b49 (neg2 b77) b82 b89
  have b29 : v 29 := u4x0 h.g15.c3056 b33 (neg2 b61) (neg2 b68)
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b35 : v 35 := u4x1 h.g18.c3495 (neg2 b91) b56 b63
  exact u3x3 (d13256 v h) (neg2 b35) (neg2 b42) (neg2 b29)

theorem d13916 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 64 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b13 : ¬ v 13 := u4x0 h.g1.c189 (neg2 b34) (neg2 b14) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  exact u4x4 h.g8.c1114 b8 b12 b13 b64

theorem d13917 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 40 ∨ v 54 ∨ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b43 : v 43 := u7x5 (d10898 v h) b54 (neg2 b71) b33 b29 b6 b49
  have b91 : v 91 := u5x4 h.g41.c7495 (neg2 b68) b33 b77 b40
  have b61 : ¬ v 61 := u4x2 h.g15.c3056 b29 b33 (neg2 b68)
  have b14 : ¬ v 14 := u6x0 (d13916 v h) b64 (neg2 b35) (neg2 b5) (neg2 b34) (neg2 b42)
  have b8 : v 8 := u5x1 h.g9.c1173 (neg2 b71) b54 b61 b14
  have b13 : ¬ v 13 := u4x2 h.g1.c215 (neg2 b8) (neg2 b43) (neg2 b48)
  exact u4x4 h.g10.c1719 (neg2 b91) b14 b56 b13

theorem d13918 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 89 ∨ v 82 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b71 : ¬ v 71 := u11x0 (d13917 v h) (neg2 b35) (neg2 b5) b56 (neg2 b34) b49 (neg2 b48) b40 b54 b77 (neg2 b42)
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b78 : ¬ v 78 := u5x0 h.g16.c3160 b29 b33 b62 b69
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b32 : ¬ v 32 := u7x0 (d11395 v h) b71 b78 (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b22 : v 22 := u4x0 h.g27.c4565 b29 b81 (neg2 b85)
  have b39 : v 39 := u5x1 h.g36.c6670 (neg2 b55) b32 b82 b89
  have b28 : ¬ v 28 := u3x1 (d13257 v h) (neg2 b22) (neg2 b42)
  have b25 : ¬ v 25 := u3x0 (d13236 v h) (neg2 b22) (neg2 b39)
  have b74 : v 74 := u4x1 h.g46.c8139 b28 b81 b49
  exact u5x5 h.g13.c2550 (neg2 b74) b25 b54 b61 b28

theorem d13919 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b84 : ¬ v 84 := u5x0 h.g17.c3322 b35 b33 b62 b69
  have b43 : v 43 := u4x1 h.g31.c5115 (neg2 b70) b77 b84
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  exact u5x5 h.g36.c6730 (neg2 b57) b4 b32 b39 b90

theorem d13920 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 89 ∨ v 82 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u13x0 (d13918 v h) (neg2 b5) b89 b82 b56 (neg2 b34) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b90 : v 90 := u8x0 (d13919 v h) b35 (neg2 b5) (neg2 b34) (neg2 b48) b69 b40 b77
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b43 : v 43 := u6x3 (d11360 v h) (neg2 b71) b54 b49 b35 (neg2 b70)
  have b91 : v 91 := u5x4 h.g41.c7495 (neg2 b68) b33 b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b84 : ¬ v 84 := u5x3 h.g49.c8537 (neg2 b63) b49 b35 (neg2 b91)
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b85 : ¬ v 85 := u4x3 h.g31.c5078 (neg2 b68) b29 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d13921 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 83 ∨ v 64 ∨ ¬ v 85 ∨ v 82 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 40 ∨ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b29 : v 29 := u5x1 h.g17.c3333 (neg2 b85) b56 b63 b35
  have b68 : ¬ v 68 := u5x0 h.g41.c7495 b33 b77 b40 b91
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b57 : ¬ v 57 := u4x0 (d11642 v h) b76 b83 (neg2 b85)
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  exact u4x4 h.g22.c4006 b43 b50 b57 b64

theorem d13922 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ v 82 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b35 : v 35 := u12x0 (d13921 v h) b83 b64 (neg2 b85) b82 b56 (neg2 b34) b49 (neg2 b48) b40 b77 b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  exact u4x4 (d11623 v h) b83 (neg2 b57) (neg2 b85) b29

theorem d13923 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 89 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u5x0 (d11347 v h) b29 b49 (neg2 b85) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b43 : v 43 := u6x1 (d11351 v h) b29 b49 (neg2 b85) b35 (neg2 b70)
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b44 : v 44 := u4x1 h.g32.c5763 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b30 : ¬ v 30 := u4x0 h.g3.c409 (neg2 b44) (neg2 b34) (neg2 b48)
  have b2 : ¬ v 2 := u4x0 h.g1.c115 (neg2 b44) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b55 : ¬ v 55 := u4x0 h.g36.c6676 b39 b32 b89
  have b86 : ¬ v 86 := u5x4 h.g32.c5435 (neg2 b57) b2 b30 b37
  have b72 : ¬ v 72 := u5x0 h.g20.c3673 b37 b40 b61 b68
  have b13 : v 13 := u4x1 h.g9.c1501 (neg2 b83) b55 b69
  exact u7x7 (d12990 v h) b38 b86 b72 (neg2 b13) b77 (neg2 b48) (neg2 b70)

theorem d13924 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 82 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b5 : ¬ v 5 := u12x0 (d13920 v h) b89 b82 b56 (neg2 b34) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b6 : v 6 := u11x0 (d13922 v h) b5 b82 b56 (neg2 b34) b49 (neg2 b48) b69 b40 (neg2 b42) b41
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : v 29 := u10x0 (d13923 v h) (neg2 b6) (neg2 b85) b89 (neg2 b34) b49 (neg2 b48) b69 b40 b77
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b32 : ¬ v 32 := u6x1 (d13391 v h) b71 (neg2 b6) (neg2 b29) (neg2 b34) (neg2 b48)
  have b31 : ¬ v 31 := u6x0 (d11282 v h) b78 (neg2 b6) b71 (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b21 : v 21 := u4x0 h.g46.c8133 b35 (neg2 b84) b49
  have b4 : ¬ v 4 := u6x0 (d12045 v h) b32 (neg2 b6) (neg2 b7) (neg2 b48) (neg2 b42)
  have b59 : v 59 := u4x2 h.g15.c3108 b31 b33 b35
  have b64 : ¬ v 64 := u4x0 (d11561 v h) b63 (neg2 b85) b56
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g35.c6535 b4 b32 b82 b89
  exact u4x4 h.g10.c1741 b15 b50 (neg2 b59) b64

theorem d13925 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 56 ∨ v 33 ∨ ¬ v 48 ∨ v 40 ∨ v 54 ∨ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7109 b33 b40 (neg2 b89)
  have b84 : ¬ v 84 := u7x3 (d12112 v h) (neg2 b89) (neg2 b7) (neg2 b48) (neg2 b47) b33 b40
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5115 (neg2 b70) b77 b84
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  exact u5x5 h.g11.c2205 (neg2 b85) b15 b56 b20 b21

theorem d13926 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 90 ∨ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b35 : ¬ v 35 := u11x1 (d13917 v h) (neg2 b71) (neg2 b5) b56 (neg2 b34) b49 (neg2 b48) b40 b54 b77 (neg2 b42)
  have b43 : v 43 := u6x3 (d11360 v h) (neg2 b71) b54 b49 b35 (neg2 b70)
  have b91 : v 91 := u5x4 h.g41.c7495 (neg2 b68) b33 b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b84 : ¬ v 84 := u5x3 h.g49.c8537 (neg2 b63) b49 b35 (neg2 b91)
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b85 : ¬ v 85 := u4x3 h.g31.c5078 (neg2 b68) b29 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d13927 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b89 : ¬ v 89 := u8x0 (d13925 v h) b56 b33 (neg2 b48) b40 b54 b77 b41
  have b82 : v 82 := u11x1 (d13924 v h) b89 b56 (neg2 b34) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b62 : v 62 := u4x2 h.g17.c3268 (neg2 b82) b33 b69
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b5 : ¬ v 5 := u10x0 (d13926 v h) (neg2 b90) b56 (neg2 b34) b49 (neg2 b48) b40 b54 (neg2 b42) b41
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : v 29 := u10x0 (d13923 v h) (neg2 b6) (neg2 b85) b89 (neg2 b34) b49 (neg2 b48) b69 b40 b77
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b32 : ¬ v 32 := u6x1 (d13391 v h) b71 (neg2 b6) (neg2 b29) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b4 : ¬ v 4 := u6x0 (d12045 v h) b32 (neg2 b6) (neg2 b7) (neg2 b48) (neg2 b42)
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b26 : v 26 := u4x1 h.g14.c2785 (neg2 b82) (neg2 b60) b69
  have b46 : v 46 := u4x3 h.g35.c6456 b4 b32 b78
  have b81 : ¬ v 81 := u5x3 h.g35.c6538 (neg2 b50) b4 b32 b89
  have b68 : ¬ v 68 := u5x0 h.g41.c7495 b33 b77 b40 b91
  have b74 : v 74 := u4x1 h.g27.c4547 b22 b81 (neg2 b85)
  have b25 : v 25 := u5x1 h.g13.c2554 (neg2 b74) b54 b27 b68
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b46) (neg2 b26) (neg2 b47)

theorem d13928 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 5 ∨ ¬ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7109 b5 b33 b40
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : v 29 := u10x0 (d13923 v h) (neg2 b6) (neg2 b85) b89 (neg2 b34) b49 (neg2 b48) b69 b40 b77
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g31.c5115 (neg2 b70) b43 b77 b84

theorem d13929 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7109 b5 b33 b40
  have b6 : ¬ v 6 := u9x0 (d13928 v h) b5 (neg2 b56) (neg2 b34) b49 (neg2 b48) b69 b40 b77
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b35 : v 35 := u5x2 h.g47.c8344 (neg2 b56) b49 b82 b89
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  exact u4x4 (d11623 v h) b83 (neg2 b57) (neg2 b85) b29

theorem d13930 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 29 ∨ ¬ v 85 ∨ ¬ v 56 ∨ v 33 ∨ v 49 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u5x3 h.g18.c3350 (neg2 b85) b29 b33 (neg2 b68)
  have b84 : v 84 := u5x3 h.g30.c5060 (neg2 b68) b29 b77 (neg2 b85)
  exact u4x4 h.g26.c4479 (neg2 b84) b49 (neg2 b56) (neg2 b63)

theorem d13931 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 6 ∨ ¬ v 56 ∨ v 33 ∨ v 49 ∨ v 69 ∨ v 40 ∨ v 54 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b82 : v 82 := u4x3 h.g47.c8328 (neg2 b56) b49 b75
  exact u4x4 h.g17.c3268 (neg2 b82) b33 b62 b69

theorem d13932 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 91 ∨ ¬ v 56 ∨ ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  exact u4x4 h.g23.c4020 b43 (neg2 b56) (neg2 b63) b49

theorem d13933 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 70 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d13934 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b56 : v 56 := u9x0 (d13927 v h) (neg2 b34) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b5 : v 5 := u9x0 (d13929 v h) (neg2 b56) (neg2 b34) b49 (neg2 b48) b69 b40 b77 (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b68 : v 68 := u9x0 (d13931 v h) b6 (neg2 b56) b33 b49 b69 b40 b54 b41
  have b91 : v 91 := u5x4 h.g41.c7495 (neg2 b68) b33 b77 b40
  have b29 : ¬ v 29 := u7x0 (d13932 v h) (neg2 b91) (neg2 b56) (neg2 b34) b49 (neg2 b48) (neg2 b42)
  have b85 : ¬ v 85 := u7x2 (d13930 v h) (neg2 b68) b29 (neg2 b56) b33 b49 b77
  have b61 : ¬ v 61 := u4x2 h.g15.c3056 b29 b33 (neg2 b68)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b43 : v 43 := u5x1 h.g24.c4116 (neg2 b71) b54 b61 b49
  have b84 : v 84 := u6x0 (d13933 v h) (neg2 b43) b85 (neg2 b5) (neg2 b70) b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b35 : v 35 := u4x2 h.g48.c8349 (neg2 b56) b49 (neg2 b84)
  have b14 : ¬ v 14 := u6x0 (d13916 v h) b64 (neg2 b35) (neg2 b5) (neg2 b34) (neg2 b42)
  have b8 : v 8 := u5x1 h.g9.c1173 (neg2 b71) b54 b61 b14
  have b12 : v 12 := u4x2 h.g10.c1731 (neg2 b91) b14 b63
  exact u4x4 h.g1.c214 (neg2 b8) (neg2 b43) (neg2 b12) (neg2 b47)

theorem d13935 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 56 ∨ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 40 ∨ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b84 : ¬ v 84 := u4x3 h.g47.c8331 (neg2 b56) b49 b75
  have b43 : v 43 := u4x1 h.g31.c5115 (neg2 b70) b77 b84
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d13936 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 5 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 85 ∨ ¬ v 56 ∨ v 34 ∨ v 49 ∨ ¬ v 70 ∨ v 69 ∨ v 40 ∨ v 77 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b44 : v 44 := u4x1 h.g32.c5763 (neg2 b70) b77 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b82 : v 82 := u4x3 h.g47.c8328 (neg2 b56) b49 b75
  have b62 : v 62 := u5x3 h.g6.c829 (neg2 b82) b5 (neg2 b50) b69
  have b30 : ¬ v 30 := u4x0 h.g3.c408 (neg2 b44) (neg2 b33) (neg2 b47)
  have b22 : v 22 := u5x1 h.g30.c5033 (neg2 b67) b77 b84 (neg2 b85)
  have b88 : ¬ v 88 := u4x3 h.g37.c6848 (neg2 b62) b39 b76
  have b23 : v 23 := u4x0 h.g32.c5218 b30 b37 b88
  exact u4x4 h.g3.c358 (neg2 b22) (neg2 b43) (neg2 b23) (neg2 b44)

theorem d13937 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 56 ∨ v 34 ∨ v 49 ∨ ¬ v 70 ∨ v 40 ∨ v 54 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g47.c8331 (neg2 b56) b49 (neg2 b84)
  have b62 : v 62 := u5x3 h.g26.c4475 (neg2 b84) b49 (neg2 b56) (neg2 b70)
  have b68 : v 68 := u5x4 h.g20.c3742 (neg2 b75) b40 b54 b41
  have b90 : v 90 := u4x3 h.g40.c7342 (neg2 b62) b40 (neg2 b75)
  exact u4x4 h.g45.c8000 (neg2 b68) b34 b41 (neg2 b90)

theorem d13938 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 84 ∨ ¬ v 56 ∨ v 34 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b85 : v 85 := u8x0 (d13935 v h) (neg2 b56) b34 b49 (neg2 b48) b40 b77 b41
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b44 : v 44 := u4x1 h.g32.c5763 (neg2 b70) b77 b84
  have b29 : ¬ v 29 := u7x5 (d13414 v h) (neg2 b56) (neg2 b47) b49 (neg2 b43) (neg2 b42) b34
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b5 : v 5 := u13x1 (d13936 v h) b84 b29 (neg2 b43) (neg2 b85) (neg2 b56) b34 b49 (neg2 b70) b69 b40 b77 b41
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b2 : ¬ v 2 := u4x0 h.g1.c114 (neg2 b44) (neg2 b5) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b72 : ¬ v 72 := u5x0 h.g20.c3679 b37 b40 b41 b68
  have b86 : ¬ v 86 := u5x4 h.g32.c5228 (neg2 b50) b2 b75 b37
  have b13 : v 13 := u4x0 h.g42.c7621 b34 b41 b86
  exact u7x7 (d12990 v h) b38 b86 b72 (neg2 b13) b77 (neg2 b48) (neg2 b70)

theorem d13939 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u8x0 (d13934 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b84 : ¬ v 84 := u8x0 (d13937 v h) (neg2 b56) b34 b49 (neg2 b70) b40 b54 b41
  have b43 : ¬ v 43 := u10x0 (d13938 v h) b84 (neg2 b56) b34 b49 (neg2 b48) b69 b40 (neg2 b42) b41
  exact u4x4 h.g31.c5115 (neg2 b70) b43 b77 b84

theorem d13940 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 64 ∨ ¬ v 5 ∨ ¬ v 85 ∨ v 56 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u5x4 h.g17.c3339 (neg2 b85) b29 b56 b34
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d13941 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 85 ∨ ¬ v 84 ∨ v 56 ∨ v 34 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b29 : v 29 := u6x0 (d13940 v h) b64 (neg2 b5) (neg2 b85) b56 b34
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b14 : v 14 := u4x0 h.g46.c8106 b35 (neg2 b84) b49
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  have b27 : v 27 := u4x2 h.g12.c2410 b22 b26 b64
  have b13 : v 13 := u4x2 h.g8.c1114 b8 b12 b64
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d13942 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 84 ∨ v 43 ∨ v 34 ∨ v 49 ∨ ¬ v 70 ∨ v 40 ∨ v 54 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  exact u4x4 h.g44.c7837 (neg2 b55) b41 b34 b89

theorem d13943 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 43 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b56 : ¬ v 56 := u8x0 (d13939 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b34 : ¬ v 34 := u8x0 (d13934 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b5 : ¬ v 5 := u8x0 (d13941 v h) (neg2 b85) (neg2 b84) b56 b34 b49 (neg2 b48) (neg2 b42)
  have b35 : v 35 := u10x0 (d13942 v h) b5 (neg2 b84) b43 b34 b49 (neg2 b70) b40 b54 b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b68 : ¬ v 68 := u5x4 h.g17.c3338 (neg2 b85) b29 b56 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b64 : ¬ v 64 := u4x0 (d11561 v h) b63 (neg2 b85) b56
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b62 : v 62 := u5x3 h.g6.c829 (neg2 b82) b5 (neg2 b50) b69
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b20 : v 20 := u4x0 h.g42.c7649 b34 b41 (neg2 b90)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b8 : v 8 := u5x1 h.g9.c1551 (neg2 b85) b56 b63 b14
  have b15 : v 15 := u5x1 h.g11.c2199 (neg2 b85) b56 b63 b21
  exact u4x4 h.g1.c131 (neg2 b8) (neg2 b15) (neg2 b13) (neg2 b20)

theorem d13944 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : ¬ v 34 := u8x0 (d13934 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b85 : ¬ v 85 := u9x0 (d13943 v h) b43 b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b35 : v 35 := u10x0 (d13942 v h) b5 (neg2 b84) b43 b34 b49 (neg2 b70) b40 b54 b41
  have b61 : v 61 := u5x3 h.g24.c4115 (neg2 b71) b43 b54 (neg2 b70)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u4x4 h.g37.c6838 (neg2 b61) b32 b39 b90

theorem d13945 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d13946 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 84 ∨ v 32 ∨ ¬ v 78 ∨ v 46 ∨ ¬ v 71 ∨ v 56 ∨ v 34 ∨ v 49 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b68 : v 68 := u4x1 (d11612 v h) (neg2 b71) b61 b54
  have b74 : ¬ v 74 := u5x0 h.g24.c4197 b46 b54 b61 b49
  have b91 : v 91 := u5x4 h.g45.c7981 (neg2 b68) b34 b77 b41
  have b88 : ¬ v 88 := u5x0 h.g18.c3419 b32 b56 b34 (neg2 b68)
  have b28 : v 28 := u4x0 h.g46.c8141 b74 (neg2 b84) (neg2 b91)
  have b22 : v 22 := u4x0 h.g27.c4549 b74 (neg2 b78) b88
  exact u3x3 (d13257 v h) (neg2 b22) (neg2 b28) (neg2 b42)

theorem d13947 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 84 ∨ ¬ v 39 ∨ v 46 ∨ v 29 ∨ ¬ v 71 ∨ v 85 ∨ v 56 ∨ v 34 ∨ v 49 ∨ v 69 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b78 : v 78 := u6x2 (d10414 v h) (neg2 b39) b85 (neg2 b7) (neg2 b35) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b55 : v 55 := u5x2 h.g16.c3148 (neg2 b78) b29 b34 b69
  have b90 : ¬ v 90 := u4x3 h.g44.c7838 (neg2 b55) b41 b34
  have b61 : ¬ v 61 := u5x0 h.g29.c4882 b29 (neg2 b71) (neg2 b78) b90
  exact u12x12 (d13946 v h) b61 (neg2 b84) b32 (neg2 b78) b46 (neg2 b71) b56 b34 b49 b54 (neg2 b42) b41

theorem d13948 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 39 ∨ v 41 ∨ v 46 ∨ v 29 ∨ ¬ v 71 ∨ v 85 ∨ v 56 ∨ v 34 ∨ v 49 ∨ v 69 ∨ v 54 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : ¬ v 35 := u14x0 (d13947 v h) (neg2 b84) (neg2 b39) b46 b29 (neg2 b71) b85 b56 b34 b49 b69 b54 (neg2 b42) b41
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8484 b35 (neg2 b84) b49
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  exact u4x4 (d11612 v h) (neg2 b71) b68 b61 b54

theorem d13949 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u8x0 (d13944 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b56 : ¬ v 56 := u8x0 (d13939 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b34 : ¬ v 34 := u8x0 (d13934 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b46 : ¬ v 46 := u6x0 (d13945 v h) (neg2 b33) (neg2 b6) b85 (neg2 b43) (neg2 b48)
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b84 : v 84 := u4x3 h.g38.c7059 (neg2 b70) b46 b77
  exact u13x13 (d13948 v h) (neg2 b84) (neg2 b39) b41 b46 b29 (neg2 b71) b85 b56 b34 b49 b69 b54 (neg2 b42)

theorem d13950 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 84 ∨ ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b28 : ¬ v 28 := u3x1 (d13257 v h) (neg2 b22) (neg2 b42)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  exact u4x4 h.g14.c2844 (neg2 b84) b28 b26 b27

theorem d13951 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 85 ∨ ¬ v 43 ∨ v 34 ∨ ¬ v 48 ∨ v 69 ∨ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g38.c7059 (neg2 b70) b46 b77
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b22 : ¬ v 22 := u5x0 (d13950 v h) (neg2 b84) (neg2 b43) (neg2 b48) (neg2 b42)
  have b29 : v 29 := u4x1 h.g27.c4565 b22 b81 (neg2 b85)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u5x5 h.g17.c3328 (neg2 b84) b35 b33 b34 b69

theorem d13952 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 43 ∨ v 34 ∨ ¬ v 70 ∨ v 77 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b32 : ¬ v 32 := u5x0 (d12776 v h) b77 (neg2 b43) (neg2 b70) (neg2 b29)
  exact u4x4 h.g16.c3141 b32 b33 b34 b35

theorem d13954 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b28 : ¬ v 28 := u3x1 (d13257 v h) (neg2 b22) (neg2 b42)
  have b25 : ¬ v 25 := u4x2 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b46)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  exact u4x4 (d9538 v h) b27 b28 b26 b25

theorem d13955 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b34 : ¬ v 34 := u8x0 (d13934 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b56 : ¬ v 56 := u8x0 (d13939 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b43 : v 43 := u8x0 (d13944 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b85 : v 85 := u8x0 (d13949 v h) b49 (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b46 : v 46 := u8x0 (d13951 v h) (neg2 b85) (neg2 b43) b34 (neg2 b48) b69 b77 (neg2 b42)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b29 : ¬ v 29 := u6x0 (d13952 v h) (neg2 b43) b34 (neg2 b70) b77 (neg2 b42)
  have b68 : ¬ v 68 := u5x4 h.g17.c3338 (neg2 b85) b29 b56 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b22 : ¬ v 22 := u5x0 (d13954 v h) (neg2 b46) (neg2 b43) (neg2 b48) (neg2 b42)
  have b84 : v 84 := u5x3 h.g30.c5051 (neg2 b67) b22 b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g14.c2846 (neg2 b85) b22 b56 (neg2 b67)
  exact u4x4 h.g49.c8520 (neg2 b63) b49 b76 (neg2 b84)

theorem d13956 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 70 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b71 : ¬ v 71 := u5x0 h.g24.c4115 b43 b54 b61 (neg2 b70)
  exact u4x4 h.g38.c7091 b5 b71 b40 (neg2 b89)

theorem d13957 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : v 49 := u7x0 (d13955 v h) (neg2 b48) b69 b40 b54 (neg2 b42) b41
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b34 : v 34 := u8x0 (d13956 v h) b6 (neg2 b49) (neg2 b70) b40 b54 (neg2 b42) b41
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  have b61 : ¬ v 61 := u9x1 (d13875 v h) (neg2 b48) b43 (neg2 b49) b35 b40 b5 (neg2 b34) b41
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b71 : ¬ v 71 := u5x0 h.g24.c4115 b43 b54 b61 (neg2 b70)
  exact u4x4 h.g42.c7577 b6 b71 b41 (neg2 b90)

theorem d13958 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ ¬ v 84 ∨ v 90 ∨ v 69 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  exact u5x5 h.g17.c3322 (neg2 b84) b35 b33 b62 b69

theorem d13959 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 33 ∨ v 61 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 48 ∨ v 69 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b64 : ¬ v 64 := u4x3 h.g5.c650 (neg2 b75) b5 b61
  have b14 : ¬ v 14 := u5x0 (d13864 v h) b64 (neg2 b6) (neg2 b49) (neg2 b42)
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b12 : v 12 := u4x1 h.g9.c1299 (neg2 b75) b61 b14
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  exact u7x7 (d13872 v h) (neg2 b12) (neg2 b33) b56 (neg2 b85) (neg2 b49) (neg2 b29) (neg2 b34)

theorem d13960 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 48 ∨ v 69 ∨ v 40 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b33 : v 33 := u6x0 (d13958 v h) b35 (neg2 b84) b90 b69 b40
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b57 : ¬ v 57 := u4x0 (d11658 v h) b5 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b62 : v 62 := u13x0 (d13959 v h) (neg2 b6) (neg2 b85) (neg2 b33) b61 b35 (neg2 b84) (neg2 b34) (neg2 b49) b48 b69 (neg2 b42) b41
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b29 : ¬ v 29 := u7x2 (d13845 v h) (neg2 b76) (neg2 b33) b57 b48 (neg2 b34) b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  exact u4x4 h.g30.c4944 (neg2 b63) b43 b29 b83

theorem d13961 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 84 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b33 : v 33 := u6x0 (d13958 v h) b35 (neg2 b84) b90 b69 b40
  have b71 : v 71 := u10x0 (d13960 v h) b35 (neg2 b84) (neg2 b34) (neg2 b49) b48 b69 b40 (neg2 b42) b41
  have b64 : ¬ v 64 := u4x1 (d11610 v h) (neg2 b71) b54 b61
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b14 : ¬ v 14 := u5x0 (d13864 v h) b64 (neg2 b6) (neg2 b49) (neg2 b42)
  have b13 : v 13 := u4x0 h.g42.c7614 (neg2 b76) b41 b48
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b8 : v 8 := u5x1 h.g9.c1173 (neg2 b71) b54 b61 b14
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g1.c131 (neg2 b8) (neg2 b13) (neg2 b20)
  exact u5x5 h.g10.c1839 (neg2 b71) b15 b19 b61 b21

theorem d13962 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 69 ∨ v 40 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d13963 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b35 : ¬ v 35 := u6x0 (d13962 v h) (neg2 b34) (neg2 b49) b69 b40 (neg2 b42)
  have b84 : ¬ v 84 := u9x1 (d13961 v h) b35 (neg2 b34) (neg2 b49) b69 b40 b54 (neg2 b42) b41
  have b64 : ¬ v 64 := u4x1 (d11600 v h) b77 b84 b43
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b82 : ¬ v 82 := u5x2 (d13844 v h) b33 b90 b35 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b14 : ¬ v 14 := u5x0 (d13864 v h) b64 (neg2 b6) (neg2 b49) (neg2 b42)
  have b68 : v 68 := u5x4 h.g20.c3742 (neg2 b75) b40 b54 b41
  have b91 : v 91 := u5x4 h.g41.c7495 (neg2 b68) b33 b77 b40
  have b58 : ¬ v 58 := u5x3 h.g10.c1714 (neg2 b91) b14 b56 b70
  have b79 : v 79 := u4x2 h.g46.c8102 b14 b35 (neg2 b91)
  have b30 : v 30 := u4x0 h.g15.c3080 b33 b58 (neg2 b68)
  have b2 : v 2 := u5x1 h.g6.c748 (neg2 b79) (neg2 b50) b62 b69
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b6) (neg2 b34)

theorem d13964 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 14 ∨ ¬ v 33 ∨ ¬ v 50 ∨ v 56 ∨ v 64 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ ¬ v 49 ∨ v 40 ∨ v 54 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b85 : v 85 := u4x3 h.g38.c7099 b5 (neg2 b75) b40
  have b61 : ¬ v 61 := u12x1 (d13874 v h) (neg2 b75) b64 b43 (neg2 b49) (neg2 b29) b35 b54 b40 b5 (neg2 b34) b41
  have b12 : ¬ v 12 := u7x0 (d13872 v h) (neg2 b33) b56 (neg2 b85) (neg2 b49) (neg2 b29) (neg2 b34)
  exact u4x4 h.g9.c1299 (neg2 b75) b12 b61 b14

theorem d13965 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 33 ∨ v 84 ∨ ¬ v 34 ∨ v 5 ∨ v 43 ∨ v 90 ∨ v 48 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b29 : ¬ v 29 := u7x2 (d13845 v h) (neg2 b76) (neg2 b33) b57 b48 (neg2 b34) b41
  exact u4x4 h.g31.c5079 (neg2 b68) b29 b84 b43

theorem d13966 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 49 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b35 : ¬ v 35 := u6x0 (d13962 v h) (neg2 b34) (neg2 b49) b69 b40 (neg2 b42)
  have b84 : ¬ v 84 := u9x1 (d13961 v h) b35 (neg2 b34) (neg2 b49) b69 b40 b54 (neg2 b42) b41
  have b64 : ¬ v 64 := u4x1 (d11600 v h) b77 b84 b43
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b33 : v 33 := u8x0 (d13963 v h) (neg2 b34) (neg2 b49) b69 b40 b54 (neg2 b42) b41
  have b82 : ¬ v 82 := u11x0 (d13965 v h) (neg2 b33) b84 (neg2 b34) b5 b43 b90 b48 b69 b40 b41
  have b71 : ¬ v 71 := u4x0 (d11731 v h) (neg2 b50) b89 b82
  have b14 : v 14 := u13x1 (d13964 v h) b82 (neg2 b33) (neg2 b50) b56 b64 b35 (neg2 b34) b43 (neg2 b49) b40 b54 b41
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  exact u5x5 (d13864 v h) (neg2 b14) b64 (neg2 b6) (neg2 b49) (neg2 b42)

theorem d13967 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 69 ∨ v 40 ∨ v 54 ∨ ¬ v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b34 : ¬ v 34 := u7x0 (d13966 v h) (neg2 b49) b69 b40 b54 (neg2 b42) b41
  have b35 : ¬ v 35 := u5x0 (d13828 v h) (neg2 b49) b34 (neg2 b42) b41
  have b85 : v 85 := u7x0 (d13830 v h) b54 b40 b43 (neg2 b49) b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b29 : v 29 := u5x1 h.g17.c3337 (neg2 b85) b56 b34 b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  exact u8x8 (d12715 v h) b35 b76 b90 (neg2 b63) (neg2 b47) b55 b34 (neg2 b29)

theorem d13968 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ ¬ v 50 ∨ v 62 ∨ v 89 ∨ v 48 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b82 : v 82 := u4x3 (d11686 v h) b75 (neg2 b50) b89
  have b26 : v 26 := u4x1 h.g14.c2784 (neg2 b82) b62 b28
  have b5 : v 5 := u5x1 h.g6.c829 (neg2 b82) (neg2 b50) b62 b69
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d13969 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 56 ∨ ¬ v 50 ∨ v 43 ∨ v 90 ∨ v 89 ∨ v 76 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b84 : ¬ v 84 := u5x0 h.g17.c3322 b35 b33 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b75 : v 75 := u4x0 (d11686 v h) (neg2 b50) b89 b82
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b91 : v 91 := u5x4 h.g41.c7489 (neg2 b68) b33 b77 b84
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  have b4 : ¬ v 4 := u7x0 (d10702 v h) b90 (neg2 b7) b76 (neg2 b63) (neg2 b42) (neg2 b5)
  have b81 : ¬ v 81 := u5x0 h.g6.c802 b4 (neg2 b50) b62 b69
  have b74 : ¬ v 74 := u5x2 h.g35.c6526 (neg2 b50) b4 b82 b89
  exact u5x5 (d13418 v h) b74 b81 b43 (neg2 b91) (neg2 b42)

theorem d13970 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 85 ∨ ¬ v 6 ∨ v 56 ∨ v 70 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  exact u5x5 h.g14.c2851 (neg2 b85) b22 b56 b27 b70

theorem d13971 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 28 ∨ ¬ v 68 ∨ v 84 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 50 ∨ v 62 ∨ v 77 ∨ v 35 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b91 : v 91 := u5x4 h.g41.c7489 (neg2 b68) b33 b77 b84
  have b81 : v 81 := u4x2 h.g46.c8156 b28 b35 (neg2 b91)
  have b32 : v 32 := u5x1 h.g16.c3241 (neg2 b81) b33 b62 b69
  have b4 : v 4 := u5x1 h.g6.c802 (neg2 b81) (neg2 b50) b62 b69
  exact u4x4 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6) (neg2 b34)

theorem d13972 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b71 : ¬ v 71 := u5x0 h.g24.c4122 b43 b54 b48 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b78 : ¬ v 78 := u4x1 (d11574 v h) b62 b69 (neg2 b50)
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b34 : v 34 := u9x0 (d13968 v h) (neg2 b6) (neg2 b50) b62 b89 b48 b69 b40 b41
  have b5 : ¬ v 5 := u14x0 (d13969 v h) (neg2 b34) (neg2 b6) b56 (neg2 b50) b43 b90 b89 b76 (neg2 b42) b35 b69 b40 b41
  have b84 : ¬ v 84 := u7x0 (d10389 v h) b78 b35 b43 b49 b5 b70
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b75 : v 75 := u4x0 (d11686 v h) (neg2 b50) b89 b82
  have b63 : v 63 := u4x0 (d11552 v h) (neg2 b50) (neg2 b85) b70
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u5x2 h.g26.c4443 (neg2 b83) b48 (neg2 b63) b49
  have b28 : ¬ v 28 := u6x0 (d13970 v h) (neg2 b85) (neg2 b6) b56 b70 (neg2 b42)
  have b33 : v 33 := u11x0 (d13971 v h) b28 (neg2 b68) b84 (neg2 b34) (neg2 b6) (neg2 b50) b62 b77 b35 b69
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b32 : ¬ v 32 := u6x0 (d13850 v h) (neg2 b33) (neg2 b29) (neg2 b6) b71 (neg2 b34)
  have b4 : v 4 := u5x1 h.g6.c802 (neg2 b81) (neg2 b50) b62 b69
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d13973 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 6 ∨ v 5 ∨ v 62 ∨ v 89 ∨ v 76 ∨ v 48 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b28 : ¬ v 28 := u6x0 (d13970 v h) (neg2 b85) (neg2 b6) b56 b70 (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b55 : v 55 := u5x2 h.g26.c4443 (neg2 b83) b48 (neg2 b63) b49
  have b4 : v 4 := u5x1 h.g6.c811 (neg2 b81) b5 b62 b69
  have b34 : v 34 := u5x2 h.g44.c7831 (neg2 b55) b41 b82 b89
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c80 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u4x4 h.g36.c6676 (neg2 b55) b39 b32 b89

theorem d13974 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 82 ∨ v 78 ∨ v 57 ∨ v 5 ∨ ¬ v 43 ∨ v 89 ∨ v 35 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b50 : ¬ v 50 := u4x1 (d11731 v h) (neg2 b71) b89 b82
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d13975 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u8x0 (d13972 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  have b78 : ¬ v 78 := u4x1 (d11576 v h) b62 b69 b5
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b85 : v 85 := u9x0 (d13974 v h) b82 b78 b57 b5 (neg2 b43) b89 b35 b40
  have b6 : v 6 := u4x1 (d11566 v h) b56 b70 (neg2 b85)
  exact u12x12 (d13973 v h) (neg2 b85) (neg2 b6) b5 b62 b89 b76 b48 b49 (neg2 b42) b35 b69 b41

theorem d13976 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 62 ∨ v 90 ∨ v 89 ∨ v 48 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b56 (neg2 b85) b70
  have b28 : ¬ v 28 := u6x0 (d13970 v h) (neg2 b85) (neg2 b6) b56 b70 (neg2 b42)
  have b84 : ¬ v 84 := u5x3 h.g49.c8518 (neg2 b63) b49 b76 b90
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b4 : ¬ v 4 := u7x0 (d10702 v h) b90 (neg2 b7) b76 (neg2 b63) (neg2 b42) (neg2 b5)
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b55 : v 55 := u5x2 h.g26.c4443 (neg2 b83) b48 (neg2 b63) b49
  have b50 : ¬ v 50 := u5x2 h.g6.c802 (neg2 b81) b4 b62 b69
  have b34 : v 34 := u5x2 h.g44.c7831 (neg2 b55) b41 b82 b89
  have b13 : v 13 := u9x0 (d12919 v h) (neg2 b83) (neg2 b63) (neg2 b55) b41 b54 b49 (neg2 b43) b48
  have b29 : v 29 := u4x0 h.g15.c3036 b50 b57 b35
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  exact u4x4 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b13) (neg2 b34)

theorem d13977 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 48 ∨ v 69 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  exact u4x4 h.g42.c7650 b20 b34 b41 b48

theorem d13978 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 76 ∨ v 70 ∨ v 48 ∨ v 49 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b82 : ¬ v 82 := u7x0 (d13977 v h) (neg2 b6) (neg2 b5) b62 b48 b69 b41
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b13 : v 13 := u4x0 h.g42.c7623 b34 b41 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b50 : ¬ v 50 := u9x2 (d13968 v h) b34 (neg2 b6) b62 b89 b48 b69 b40 b41
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b63 : ¬ v 63 := u8x3 (d12715 v h) b35 b76 b90 (neg2 b47) b55 b34 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b25 : v 25 := u5x1 h.g14.c2757 (neg2 b81) b26 b62 b28
  have b86 : v 86 := u4x3 h.g38.c7135 b12 b33 b40
  have b2 : v 2 := u5x1 h.g7.c928 (neg2 b86) b56 b63 b70
  have b23 : v 23 := u5x1 h.g14.c2872 (neg2 b86) b56 b63 b70
  have b4 : v 4 := u5x1 h.g6.c793 (neg2 b81) b55 b62 b69
  exact u4x4 h.g0.c50 (neg2 b2) (neg2 b23) (neg2 b4) (neg2 b25)

theorem d13979 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 34 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 48 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b71 : v 71 := u6x1 (d13436 v h) (neg2 b32) (neg2 b29) b85 (neg2 b6) (neg2 b34)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b53 : v 53 := u4x1 h.g23.c4095 b46 b48 b49
  have b22 : v 22 := u5x1 h.g12.c2468 (neg2 b71) b54 b61 (neg2 b67)
  exact u7x7 (d13263 v h) (neg2 b53) (neg2 b22) b33 b89 (neg2 b42) b62 (neg2 b29)

theorem d13980 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 33 ∨ ¬ v 5 ∨ v 62 ∨ v 90 ∨ v 49 ∨ v 35 ∨ v 69 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b81 : ¬ v 81 := u5x0 h.g16.c3241 b32 b33 b62 b69
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b26 : v 26 := u5x1 h.g40.c7297 (neg2 b60) b33 b40 b90
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d13981 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 74 ∨ ¬ v 83 ∨ v 4 ∨ v 56 ∨ ¬ v 6 ∨ v 90 ∨ v 76 ∨ v 70 ∨ v 49 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  have b88 : ¬ v 88 := u5x0 h.g7.c985 b4 b56 (neg2 b57) b70
  have b27 : v 27 := u4x0 h.g42.c7654 b74 (neg2 b83) b88
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13982 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u8x0 (d13975 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b43 : v 43 := u8x0 (d13972 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b82 : ¬ v 82 := u7x0 (d13977 v h) (neg2 b6) (neg2 b5) b62 b48 b69 b41
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b85 : ¬ v 85 := u15x1 (d13976 v h) b82 (neg2 b6) (neg2 b5) (neg2 b43) b62 b90 b89 b48 b54 b49 (neg2 b42) b35 b69 b41
  have b34 : v 34 := u12x0 (d13978 v h) (neg2 b6) (neg2 b5) (neg2 b43) b76 b70 b48 b49 b35 b69 b40 b41
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b32 : v 32 := u9x0 (d13980 v h) b33 (neg2 b5) b62 b90 b49 b35 b69 b40
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b29 : ¬ v 29 := u13x1 (d13979 v h) (neg2 b32) b33 (neg2 b34) b85 (neg2 b6) (neg2 b43) b48 b54 b49 (neg2 b42) b40 b41
  have b78 : ¬ v 78 := u5x0 h.g16.c3162 b29 b33 b62 b35
  have b83 : v 83 := u7x2 (d13550 v h) b70 b82 b29 b41 b40 b35
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b57 : ¬ v 57 := u11x0 (d13981 v h) b74 (neg2 b83) b4 b56 (neg2 b6) b90 b76 b70 b49 b35
  exact u4x4 h.g15.c3054 b29 b33 b57 b35

theorem d13983 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 75 ∨ ¬ v 57 ∨ v 56 ∨ v 85 ∨ v 78 ∨ v 6 ∨ ¬ v 43 ∨ v 90 ∨ v 76 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  have b22 : v 22 := u4x0 h.g27.c4546 b74 b81 b88
  have b26 : v 26 := u4x0 h.g39.c7174 (neg2 b75) b81 b88
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d13984 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 32 ∨ v 85 ∨ v 29 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b6 : ¬ v 6 := u8x0 (d13982 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b78 : ¬ v 78 := u6x2 (d10437 v h) b40 (neg2 b68) b41 b29 b70
  have b5 : v 5 := u8x0 (d13975 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b43 : v 43 := u8x0 (d13972 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b50 : ¬ v 50 := u4x1 (d11731 v h) (neg2 b71) b89 b82
  have b83 : v 83 := u7x2 (d13550 v h) b70 b82 b29 b41 b40 b35
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b55 : v 55 := u5x2 h.g26.c4438 (neg2 b83) b48 b62 b69
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b4 : v 4 := u11x0 (d13983 v h) (neg2 b75) (neg2 b57) b56 b85 b78 b6 (neg2 b43) b90 b76 b70
  have b63 : ¬ v 63 := u7x4 (d10702 v h) (neg2 b4) b90 (neg2 b7) b76 (neg2 b42) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b91 : ¬ v 91 := u5x0 h.g18.c3494 b35 b56 b63 (neg2 b68)
  have b84 : ¬ v 84 := u5x0 h.g17.c3322 b35 b33 b62 b69
  exact u5x5 h.g41.c7489 (neg2 b68) b33 b77 b84 b91

theorem d13985 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 71 ∨ ¬ v 34 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 62 ∨ v 54 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b33 : v 33 := u4x1 h.g17.c3268 (neg2 b82) b62 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  exact u5x5 h.g10.c1827 (neg2 b71) b15 b54 b20 b21

theorem d13986 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u8x0 (d13982 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b43 : v 43 := u8x0 (d13972 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b5 : v 5 := u8x0 (d13975 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b34 : v 34 := u4x1 h.g42.c7596 b6 b41 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b82 : ¬ v 82 := u8x0 (d13985 v h) (neg2 b71) (neg2 b34) (neg2 b5) (neg2 b43) b62 b54 b69
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b85 : ¬ v 85 := u4x3 (d11566 v h) b56 b6 b70
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b78 : ¬ v 78 := u6x2 (d10437 v h) b40 (neg2 b68) b41 b29 b70
  have b83 : v 83 := u7x2 (d13550 v h) b70 b82 b29 b41 b40 b35
  have b55 : v 55 := u5x2 h.g26.c4438 (neg2 b83) b48 b62 b69
  have b32 : ¬ v 32 := u11x1 (d13984 v h) b82 b85 b29 b54 b49 (neg2 b42) b35 b69 b40 b41
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d13987 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 35 ∨ v 69 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : ¬ v 48 := u6x0 (d13957 v h) b69 b40 b54 (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b43 : v 43 := u8x0 (d13972 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b5 : v 5 := u8x0 (d13975 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b6 : ¬ v 6 := u8x0 (d13982 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b34 : v 34 := u4x1 h.g42.c7596 b6 b41 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b82 : ¬ v 82 := u8x0 (d13985 v h) (neg2 b71) (neg2 b34) (neg2 b5) (neg2 b43) b62 b54 b69
  have b56 : ¬ v 56 := u5x0 h.g47.c8344 b49 b35 b82 b89
  have b29 : v 29 := u8x0 (d13986 v h) b54 b49 (neg2 b42) b35 b69 b40 b41
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b84 : ¬ v 84 := u5x0 h.g17.c3322 b35 b33 b62 b69
  have b32 : v 32 := u9x0 (d13980 v h) b33 (neg2 b5) b62 b90 b49 b35 b69 b40
  have b91 : v 91 := u5x4 h.g41.c7489 (neg2 b68) b33 b77 b84
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b63 : v 63 := u5x3 h.g18.c3494 (neg2 b91) b35 b56 (neg2 b68)
  exact u5x5 h.g37.c6874 (neg2 b63) b46 b76 b39 b90

theorem d13988 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 54 ∨ v 40 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b42 : v 42 := u4x2 h.g47.c8298 (neg2 b54) b35 b49
  have b77 : ¬ v 77 := u4x1 (d13914 v h) (neg2 b54) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b34 : v 34 := u4x1 h.g43.c7812 (neg2 b54) b41 b48
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b5 : v 5 := u11x4 (d13965 v h) (neg2 b82) (neg2 b33) b84 (neg2 b34) b43 b90 b48 b69 b40 b41
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  have b83 : ¬ v 83 := u4x0 h.g7.c862 b6 (neg2 b50) b69
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b63 : ¬ v 63 := u5x0 h.g30.c4933 b43 (neg2 b71) b83 b90
  have b61 : ¬ v 61 := u5x0 h.g48.c8461 b35 b76 b83 b90
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b12 : v 12 := u4x1 h.g9.c1486 (neg2 b82) b62 b69
  have b91 : ¬ v 91 := u5x0 h.g18.c3494 b35 b56 b63 (neg2 b68)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b60 : ¬ v 60 := u5x0 h.g48.c8454 b28 b35 b83 b49
  have b53 : ¬ v 53 := u5x2 h.g12.c2478 (neg2 b71) b22 b61 b28
  have b11 : v 11 := u4x0 h.g8.c1146 b53 b60 b14
  exact u4x4 h.g1.c184 (neg2 b11) (neg2 b32) (neg2 b12) (neg2 b33)

theorem d13989 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 40 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u4x2 h.g47.c8298 (neg2 b54) b35 b49
  have b77 : ¬ v 77 := u4x1 (d13914 v h) (neg2 b54) (neg2 b42) b41
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b34 : v 34 := u4x1 h.g43.c7812 (neg2 b54) b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  have b29 : ¬ v 29 := u7x0 (d13988 v h) (neg2 b54) b40 b35 b48 b49 b41
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b5 : v 5 := u4x1 h.g6.c841 (neg2 b82) (neg2 b57) b69
  exact u12x12 (d13891 v h) b90 (neg2 b33) (neg2 b57) b61 b29 b48 b84 (neg2 b82) b40 (neg2 b5) (neg2 b34) b41

theorem d13990 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 21 ∨ v 62 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b5 : v 5 := u4x1 h.g6.c838 (neg2 b82) b62 b69
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b21)

theorem d13991 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 35 ∨ v 41 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u6x0 (d13989 v h) b40 b35 b48 b49 b41
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b42 : ¬ v 42 := u7x2 (d13987 v h) b54 b49 b35 b69 b40 b41
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b62 : ¬ v 62 := u4x2 (d12812 v h) b41 b40 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b21 : v 21 := u4x0 h.g46.c8136 b35 b42 b49
  have b14 : v 14 := u4x0 h.g46.c8109 b35 b42 b49
  have b84 : ¬ v 84 := u5x2 (d10337 v h) b41 b49 b40 b42
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b83 : ¬ v 83 := u5x0 h.g26.c4438 b48 b55 b62 b69
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b82 : ¬ v 82 := u4x0 (d13990 v h) (neg2 b21) b62 b69
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  exact u4x4 h.g1.c132 (neg2 b8) (neg2 b15) (neg2 b14) (neg2 b21)

theorem d13992 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 82 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b40 : v 40 := u5x0 (d13991 v h) b35 b41 b48 b49
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b21 : v 21 := u4x0 h.g46.c8136 b35 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b78 : ¬ v 78 := u5x1 (d10891 v h) b35 b42 b43 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b84 : ¬ v 84 := u5x0 h.g26.c4471 b49 b55 b48 b69
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b68 : ¬ v 68 := u5x0 h.g41.c7489 b33 b77 b84 b91
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b19 : v 19 := u4x1 h.g11.c1951 (neg2 b75) b20 b68
  have b18 : v 18 := u5x1 h.g10.c1906 (neg2 b74) b54 b20 b68
  have b5 : v 5 := u4x0 h.g38.c7093 (neg2 b75) b78 b85
  exact u4x4 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b5) (neg2 b19)

theorem d13993 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 42 ∨ v 70 ∨ v 69 ∨ ¬ v 6 ∨ ¬ v 75 ∨ v 56 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b85 : ¬ v 85 := u5x0 h.g11.c2203 b15 b56 b20 b70
  have b78 : ¬ v 78 := u5x0 h.g11.c2032 b15 b19 b20 b69
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d13994 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : v 40 := u5x0 (d13991 v h) b35 b41 b48 b49
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b76 : ¬ v 76 := u5x2 (d12931 v h) b49 b82 b48 b35
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b42 : v 42 := u6x0 (d13992 v h) b82 b35 b48 b49 b41
  have b21 : ¬ v 21 := u8x0 (d13993 v h) (neg2 b42) b70 b69 (neg2 b6) (neg2 b75) b56 (neg2 b40)
  have b52 : ¬ v 52 := u5x0 h.g47.c8238 b21 b35 b82 b49
  have b84 : ¬ v 84 := u4x2 h.g46.c8133 b21 b35 b49
  have b80 : v 80 := u4x2 h.g46.c8130 b21 b35 b49
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b66 : v 66 := u4x3 h.g19.c3580 b38 b52 b41
  have b62 : ¬ v 62 := u5x0 h.g34.c6196 b38 b76 (neg2 b80) b90
  have b15 : v 15 := u5x1 h.g30.c5007 (neg2 b66) b77 b84 b43
  have b31 : v 31 := u5x1 h.g16.c3214 (neg2 b80) b33 b62 b69
  have b19 : ¬ v 19 := u3x1 (d13240 v h) (neg2 b15) (neg2 b40)
  have b17 : ¬ v 17 := u4x2 h.g2.c254 (neg2 b15) (neg2 b29) (neg2 b31)
  exact u5x5 h.g11.c2081 (neg2 b80) b17 b19 b62 (neg2 b66)

theorem d13995 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 62 ∨ ¬ v 42 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : v 40 := u5x0 (d13991 v h) b35 b41 b48 b49
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b28 : ¬ v 28 := u6x0 (d13970 v h) (neg2 b85) (neg2 b6) b56 b70 (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b55 : v 55 := u5x2 h.g26.c4443 (neg2 b83) b48 (neg2 b63) b49
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b39 : v 39 := u5x1 h.g37.c6844 (neg2 b62) b76 (neg2 b81) b90
  have b46 : v 46 := u4x1 h.g37.c6873 (neg2 b63) b76 (neg2 b81)
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d13996 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 69 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u5x0 (d13994 v h) b35 b48 b49 b41
  have b40 : v 40 := u5x0 (d13991 v h) b35 b41 b48 b49
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b85 : ¬ v 85 := u8x0 (d13995 v h) (neg2 b6) (neg2 b62) (neg2 b42) b35 b48 b49 b41
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b33 : v 33 := u4x1 h.g38.c7105 b5 (neg2 b82) b85
  have b54 : v 54 := u5x2 h.g24.c4122 (neg2 b71) b43 b48 b49
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b84 : v 84 := u6x1 (d13882 v h) b29 b35 (neg2 b54) b43 b5
  exact u5x5 h.g47.c8277 (neg2 b54) b35 b75 (neg2 b84) b49

theorem d13997 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b82 : v 82 := u5x0 (d13994 v h) b35 b48 b49 b41
  have b42 : ¬ v 42 := u6x0 (d13996 v h) b69 b35 b48 b49 b41
  have b21 : v 21 := u4x0 h.g46.c8136 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  exact u4x4 (d13990 v h) (neg2 b82) (neg2 b21) b62 b69

theorem d13998 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u5x0 (d13997 v h) b35 b48 b49 b41
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b42 : ¬ v 42 := u3x1 (d13915 v h) (neg2 b77) b41
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  exact u5x5 h.g47.c8289 (neg2 b54) b35 (neg2 b77) b42 b49

theorem d13999 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b34 : v 34 := u4x2 h.g45.c8028 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b42 : ¬ v 42 := u3x1 (d13915 v h) (neg2 b77) b41
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u5x2 h.g21.c3815 (neg2 b77) b42 b41 (neg2 b69)
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b90 : ¬ v 90 := u5x0 h.g22.c3954 b41 b56 b63 b42
  have b55 : ¬ v 55 := u5x2 h.g21.c3806 (neg2 b77) b42 b41 (neg2 b69)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b83 : ¬ v 83 := u5x0 h.g26.c4440 b48 b55 b62 b49
  have b64 : ¬ v 64 := u4x0 (d11699 v h) (neg2 b71) b84 b43
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b29 : ¬ v 29 := u7x2 (d12543 v h) (neg2 b77) b49 b64 b57 (neg2 b35) b42
  exact u4x4 h.g15.c3043 b29 (neg2 b54) b57 b64

theorem d14000 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 6 ∨ v 42 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b40 : v 40 := u4x2 h.g21.c3816 (neg2 b77) b42 b41
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b82 : ¬ v 82 := u4x0 (d13990 v h) (neg2 b21) b62 b69
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  exact u4x4 (d11698 v h) (neg2 b50) b82 (neg2 b71) b43

end Cached8101.SevenCore
